import OMAStatements.S_mo_346534

/-!
On the one-point compactification of `ℕ`, give `n` mass `2⁻ⁿ` and give infinity mass `1`.
The multiplier by `2⁻ⁿ` on the finite atoms and by `0` at infinity is a norm-convergent
sum of positive rank-one operators. Its square has kernel `2⁻ⁿ` at `(n, n)` and zero
elsewhere. A kernel for the multiplier has diagonal values `1` on the finite atoms
and `0` at infinity, which violates continuity.
-/

open Filter InnerProductSpace MeasureTheory OnePoint Set Topology
open scoped Classical ENNReal

namespace OMA.Mo346534

noncomputable section

private abbrev X := OnePoint ℕ

local instance : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private lemma weight_summable : Summable weight :=
  summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)

private def μ : Measure X :=
  Measure.dirac OnePoint.infty +
    Measure.sum (fun n : ℕ => ENNReal.ofReal (weight n) • Measure.dirac (n : X))

local instance : IsFiniteMeasure μ := by
  constructor
  simp only [μ, Measure.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, Measure.sum_apply _ MeasurableSet.univ,
    Measure.smul_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (weight_pos n).le) weight_summable]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

private lemma μ_nat (n : ℕ) : μ {(n : X)} = ENNReal.ofReal (weight n) := by
  classical
  simp only [μ, Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, OnePoint.infty_ne_coe, if_false, zero_add]
  rw [tsum_eq_single n]
  · simp
  · intro j hj
    rw [if_neg (fun h => hj (OnePoint.coe_injective h)), mul_zero]

private lemma μ_infty : μ {OnePoint.infty} = 1 := by
  classical
  simp [μ, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma μ_pos (x : X) : 0 < μ {x} := by
  induction x using OnePoint.rec with
  | infty => simp [μ_infty]
  | coe n => exact μ_nat n ▸ ENNReal.ofReal_pos.mpr (weight_pos n)

local instance : μ.IsOpenPosMeasure where
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    exact ((μ_pos x).trans_le (measure_mono (singleton_subset_iff.mpr hx))).ne'

private lemma pointwise {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) (x : X) : P x := by
  by_contra hx
  rw [ae_iff] at h
  exact (μ_pos x).not_ge (h ▸ measure_mono (singleton_subset_iff.mpr hx))

private lemma mass_nat (n : ℕ) : μ.real {(n : X)} = weight n := by
  simp [measureReal_def, μ_nat, (weight_pos n).le]

private lemma mass_infty : μ.real {OnePoint.infty} = 1 := by
  simp [measureReal_def, μ_infty]

private lemma mass_pos (x : X) : 0 < μ.real {x} :=
  ENNReal.toReal_pos (μ_pos x).ne' (measure_ne_top μ _)

private abbrev H := Lp ℝ 2 μ

private def atom (x : X) : H :=
  indicatorConstLp 2 (measurableSet_singleton x) (measure_ne_top μ _) 1

private lemma atom_apply (x y : X) :
    atom x y = ({x} : Set X).indicator (fun _ => (1 : ℝ)) y :=
  pointwise indicatorConstLp_coeFn y

private lemma integral_atom (g : X → ℝ) (x : X) :
    (∫ y, g y * atom x y ∂μ) = μ.real {x} * g x := by
  calc
    (∫ y, g y * atom x y ∂μ) = ∫ y, ({x} : Set X).indicator g y ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      change g y * atom x y = _
      rw [atom_apply]
      by_cases h : y ∈ ({x} : Set X) <;> simp [h]
    _ = _ := by
      rw [integral_indicator (measurableSet_singleton x), integral_singleton, smul_eq_mul]

private lemma inner_atom (x : X) (f : H) :
    ⟪atom x, f⟫_ℝ = μ.real {x} * f x := by
  rw [L2.inner_def]
  simpa only [Real.inner_apply, mul_comm] using integral_atom f x

private def eval (x : X) : H →L[ℝ] ℝ :=
  (μ.real {x})⁻¹ • innerSL ℝ (atom x)

private lemma eval_apply (x : X) (f : H) : eval x f = f x := by
  change (μ.real {x})⁻¹ * ⟪atom x, f⟫_ℝ = f x
  rw [inner_atom, ← mul_assoc, inv_mul_cancel₀ (mass_pos x).ne', one_mul]

private def summand (n : ℕ) : H →L[ℝ] H :=
  rankOne ℝ (atom (n : X)) (atom (n : X))

private lemma norm_summand (n : ℕ) : ‖summand n‖ = weight n := by
  rw [summand, norm_rankOne, ← pow_two, ← real_inner_self_eq_norm_sq, inner_atom, mass_nat,
    atom_apply]
  simp

private lemma summand_summable : Summable summand := by
  apply Summable.of_norm
  simpa only [norm_summand] using weight_summable

private def S : H →L[ℝ] H := ∑' n, summand n

private def diagonal (x : X) : ℝ := x.elim 0 weight

private lemma summand_apply (n : ℕ) (f : H) (x : X) :
    summand n f x = if x = (n : X) then weight n * f x else 0 := by
  rw [summand, rankOne_apply]
  rw [pointwise (Lp.coeFn_smul ⟪atom (n : X), f⟫_ℝ (atom (n : X))) x]
  rw [inner_atom, mass_nat]
  change (weight n * f (n : X)) * atom (n : X) x = _
  rw [atom_apply]
  by_cases hx : x = (n : X) <;> simp [hx]

private lemma S_apply (f : H) (x : X) : S f x = diagonal x * f x := by
  have h := (summand_summable.hasSum.mapL (ContinuousLinearMap.apply ℝ H f)).mapL (eval x)
  change HasSum (fun n => eval x (summand n f)) (eval x (S f)) at h
  simp only [eval_apply, summand_apply] at h
  rw [← h.tsum_eq]
  induction x using OnePoint.rec with
  | infty => simp [diagonal]
  | coe k =>
    rw [tsum_eq_single k]
    · simp [diagonal]
    · intro n hn
      simp [Ne.symm hn]

private lemma diagonal_nonneg (x : X) : 0 ≤ diagonal x := by
  induction x using OnePoint.rec with
  | infty => simp [diagonal]
  | coe n => exact (weight_pos n).le

private lemma S_positive : S.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro f g
    change ⟪S f, g⟫_ℝ = ⟪f, S g⟫_ℝ
    simp only [L2.inner_def, Real.inner_apply, S_apply]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by dsimp; ring
  · intro f
    change 0 ≤ ⟪S f, f⟫_ℝ
    simp only [L2.inner_def, Real.inner_apply, S_apply]
    apply integral_nonneg
    intro x
    dsimp
    nlinarith only [mul_nonneg (diagonal_nonneg x) (sq_nonneg (f x))]

private lemma summand_compact (n : ℕ) : IsCompactOperator (summand n) := by
  let e := atom (n : X)
  let A : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  exact (isCompactOperator_of_locallyCompactSpace_rng A).comp_clm (innerSL ℝ e)

private lemma S_compact : IsCompactOperator S := by
  apply isCompactOperator_of_tendsto summand_summable.hasSum
  apply Filter.Eventually.of_forall
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | insert n s hn ih =>
    rw [Finset.sum_insert hn]
    exact (summand_compact n).add ih

private def K (x y : X) : ℝ := if x = y then diagonal x else 0

private lemma diagonal_continuous : Continuous diagonal := by
  refine (OnePoint.continuous_iff_from_nat diagonal).mpr ?_
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)

private lemma isolated (n : ℕ) : IsOpen ({(n : X)} : Set X) := by
  simpa only [Set.image_singleton] using
    OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({n} : Set ℕ))

private lemma K_continuous : Continuous (fun p : X × X => K p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨x, y⟩
  by_cases h : x = y
  · subst y
    induction x using OnePoint.rec with
    | infty =>
      let q : X × X := (OnePoint.infty, OnePoint.infty)
      change Tendsto (fun p : X × X => K p.1 p.2) (𝓝 q) (𝓝 (K q.1 q.2))
      rw [show K q.1 q.2 = 0 by simp [K, q, diagonal]]
      refine squeeze_zero (g := fun p : X × X => diagonal p.1) (fun p => ?_) (fun p => ?_) ?_
      · unfold K
        split
        · exact diagonal_nonneg _
        · exact le_rfl
      · show K p.1 p.2 ≤ diagonal p.1
        unfold K
        split
        · exact le_rfl
        · exact diagonal_nonneg _
      · exact (diagonal_continuous.comp continuous_fst).continuousAt (x := q)
    | coe n =>
      refine (continuousAt_const (y := weight n)).congr_of_eventuallyEq ?_
      have hn := ((isolated n).prod (isolated n)).mem_nhds
        (show ((n : X), (n : X)) ∈ ({(n : X)} : Set X) ×ˢ {(n : X)} by simp)
      filter_upwards [hn] with p hp
      obtain ⟨hp₁, hp₂⟩ := hp
      simp [K, diagonal, mem_singleton_iff.mp hp₁, mem_singleton_iff.mp hp₂]
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hn : {p : X × X | p.1 ≠ p.2} ∈ 𝓝 (x, y) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h
    filter_upwards [hn] with p hp
    exact if_neg hp

private lemma T_positive : (S ∘L S).IsPositive := by
  have h : S.adjoint = S := S_positive.isSelfAdjoint
  simpa only [h] using ContinuousLinearMap.isPositive_adjoint_comp_self S

private lemma T_kernel (f : H) :
    ((S ∘L S) f : X → ℝ) =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ := by
  apply Filter.Eventually.of_forall
  intro x
  change S (S f) x = (∫ y, K x y * f y ∂μ)
  rw [S_apply, S_apply]
  have hk : (fun y => K x y * f y) =
      (fun y => (diagonal x * f y) * atom x y) := by
    funext y
    rw [atom_apply]
    by_cases h : x = y
    · subst y
      simp [K]
    · simp [K, h, Ne.symm h]
  rw [hk, integral_atom]
  induction x using OnePoint.rec with
  | infty => simp [diagonal]
  | coe n => simp [diagonal, mass_nat]

private lemma obstruction (k : X → X → ℝ) (hk : Continuous (fun p : X × X => k p.1 p.2))
    (hrepr : ∀ f : H, (S f : X → ℝ) =ᵐ[μ] fun x => ∫ y, k x y * f y ∂μ) : False := by
  have hdiag (x : X) : μ.real {x} * k x x = diagonal x := by
    have h := pointwise (hrepr (atom x)) x
    change S (atom x) x = (∫ y, k x y * atom x y ∂μ) at h
    rw [S_apply, atom_apply x x, indicator_of_mem (mem_singleton x), mul_one, integral_atom] at h
    exact h.symm
  have hn (n : ℕ) : k (n : X) (n : X) = 1 := by
    have h := hdiag (n : X)
    rw [mass_nat, diagonal, OnePoint.elim_some] at h
    exact mul_left_cancel₀ (weight_pos n).ne' (h.trans (mul_one _).symm)
  have hinfty : k OnePoint.infty OnePoint.infty = 0 := by
    simpa [mass_infty, diagonal] using hdiag OnePoint.infty
  have hcoe : Tendsto (fun n : ℕ => (n : X)) atTop (𝓝 (OnePoint.infty : X)) :=
    (OnePoint.continuous_iff_from_nat (id : X → X)).mp continuous_id
  have hlim : Tendsto (fun n : ℕ => k (n : X) (n : X)) atTop
      (𝓝 (k OnePoint.infty OnePoint.infty)) :=
    hk.continuousAt.tendsto.comp (hcoe.prodMk_nhds hcoe)
  simp only [hn, hinfty] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

private lemma counterexample : ¬ (type_of% @OMA.S_mo_346534.main) := by
  intro h
  obtain ⟨k, hk, hrepr⟩ :=
    h X μ (S ∘L S) K T_positive (S_compact.comp_clm S) K_continuous T_kernel S S_positive rfl
  exact obstruction k hk hrepr

end

end OMA.Mo346534

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346534.main) := by
  exact OMA.Mo346534.counterexample
