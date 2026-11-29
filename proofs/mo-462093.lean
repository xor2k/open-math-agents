import OMAStatements.S_mo_462093
import Mathlib

/-!
Disproof for mo-462093. Triple: `V = H = ℓ²(ℕ)` as sets of sequences, with the inclusion
`V → H` given by the diagonal map `x ↦ (x_n / 2 ^ n)_n`. Counterexample (for `p = q = 2`):
`u t = (t * rho t ^ n)_n` with `rho t = 1 / (1 + t ^ 4)`. Then `‖u t‖_V ^ 2 = t ^ 2 / (1 - rho t ^ 2)`
is at least `1 / (2 t)` on `(0,1)`, so `u` is not in `L²(0,1;V)`; `‖u t‖_H ^ 2` is a `C¹` function
of `t`; and `t ↦ u t` is differentiable in `H` (hence in `V'`) with continuous derivative.
-/

namespace OMA.P462093
open MeasureTheory Set Filter Topology ENNReal

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

lemma w_abs_le (n : ℕ) : |((1 / 2 : ℝ)) ^ n| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

noncomputable def diagLin : L2 →ₗ[ℝ] L2 where
  toFun x := ⟨fun n => (1 / 2 : ℝ) ^ n * x n, (lp.memℓp x).mono' (fun n => by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (w_abs_le n))⟩
  map_add' x y := by
    ext n
    change (1 / 2 : ℝ) ^ n * ((x + y : L2) n) = (1 / 2 : ℝ) ^ n * x n + (1 / 2 : ℝ) ^ n * y n
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext n
    simp
    ring

lemma diagLin_apply (x : L2) (n : ℕ) : diagLin x n = (1 / 2 : ℝ) ^ n * x n := rfl

noncomputable def diag : L2 →L[ℝ] L2 := diagLin.mkContinuous 1 (fun x => by
  rw [one_mul]
  refine lp.norm_mono (by norm_num) (fun n => ?_)
  rw [diagLin_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (w_abs_le n))

lemma diag_apply (x : L2) (n : ℕ) : diag x n = (1 / 2 : ℝ) ^ n * x n := rfl

lemma diag_norm_le (x : L2) : ‖diag x‖ ≤ ‖x‖ := by
  have := diagLin.mkContinuous_norm_le (C := 1) zero_le_one (fun x => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) (fun n => ?_)
    rw [diagLin_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (w_abs_le n))
  calc ‖diag x‖ ≤ ‖diag‖ * ‖x‖ := diag.le_opNorm x
    _ ≤ 1 * ‖x‖ := by gcongr; exact this
    _ = ‖x‖ := one_mul _

lemma diag_inj : Function.Injective diag := by
  intro x y h
  ext n
  have h1 : diag x n = diag y n := by rw [h]
  rw [diag_apply, diag_apply] at h1
  exact mul_left_cancel₀ (by positivity) h1

lemma diag_adj : ContinuousLinearMap.adjoint diag = diag := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext n
  simp [diag_apply]
  ring

lemma dense_diag : DenseRange diag := by
  have h1 : (diag.range)ᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, diag_adj]
    exact LinearMap.ker_eq_bot.mpr diag_inj
  have h2 := (Submodule.topologicalClosure_eq_top_iff).mpr h1
  exact (Submodule.dense_iff_topologicalClosure_eq_top).mpr h2

lemma J_eq (h : L2) : (innerSL ℝ h).comp diag = InnerProductSpace.toDual ℝ L2 (diag h) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  conv_rhs => rw [← diag_adj]
  rw [ContinuousLinearMap.adjoint_inner_left]

lemma dense_J : DenseRange (fun h : L2 => (innerSL ℝ h).comp diag) := by
  have : (fun h : L2 => (innerSL ℝ h).comp diag) = (InnerProductSpace.toDual ℝ L2) ∘ diag := by
    funext h
    exact J_eq h
  rw [this]
  exact (InnerProductSpace.toDual ℝ L2).surjective.denseRange.comp dense_diag
    (InnerProductSpace.toDual ℝ L2).continuous

lemma single_eq (x : L2) (n : ℕ) :
    (lp.single 2 n (x n) : L2) = x n • (lp.single 2 n (1 : ℝ) : L2) := by
  rw [← lp.single_smul]
  simp

instance sepL2 : TopologicalSpace.SeparableSpace L2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hs : TopologicalSpace.IsSeparable
      (Set.range (fun n : ℕ => (lp.single 2 n (1 : ℝ) : L2))) :=
    (Set.countable_range _).isSeparable
  have h2 := (hs.span (R := ℝ)).closure
  refine h2.mono ?_
  intro x _
  have hx := lp.hasSum_single (p := 2) (by norm_num) x
  refine mem_closure_of_tendsto hx (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  rw [single_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-! ### The counterexample `u t = (t * rho t ^ n)_n` with `rho t = 1 / (1 + t ^ 4)` -/

noncomputable def rho (t : ℝ) : ℝ := (1 + t ^ 4)⁻¹

noncomputable def drho (t : ℝ) : ℝ := -(4 * t ^ 3) / (1 + t ^ 4) ^ 2

lemma den_pos (t : ℝ) : 0 < 1 + t ^ 4 := by positivity

lemma rho_pos (t : ℝ) : 0 < rho t := inv_pos.mpr (den_pos t)

lemma rho_le_one (t : ℝ) : rho t ≤ 1 := by
  unfold rho
  apply inv_le_one_of_one_le₀
  nlinarith [sq_nonneg (t ^ 2)]

lemma rho_lt_one {t : ℝ} (ht : t ≠ 0) : rho t < 1 := by
  unfold rho
  apply inv_lt_one_of_one_lt₀
  have : 0 < t ^ 4 := by positivity
  linarith

lemma rho_mul (t : ℝ) : rho t * (1 + t ^ 4) = 1 := inv_mul_cancel₀ (den_pos t).ne'

lemma rho_ge (t : ℝ) : 1 - t ^ 4 ≤ rho t := by
  have key : rho t - (1 - t ^ 4) = t ^ 8 * rho t := by
    have h := rho_mul t
    linear_combination (1 - t ^ 4) * h
  have : 0 ≤ t ^ 8 * rho t := mul_nonneg (by positivity) (rho_pos t).le
  linarith

lemma rho_contDiff : ContDiff ℝ 1 rho :=
  (contDiff_const.add (contDiff_id.pow 4)).inv (fun t => (den_pos t).ne')

lemma rho_hasDerivAt (t : ℝ) : HasDerivAt rho (drho t) t := by
  have h : HasDerivAt rho _ t := ((hasDerivAt_pow 4 t).const_add 1).inv (den_pos t).ne'
  refine h.congr_deriv ?_
  unfold drho
  norm_num

lemma drho_cont : Continuous drho := by
  unfold drho
  exact (continuous_const.mul (continuous_id.pow 3)).neg.div
    ((continuous_const.add (continuous_id.pow 4)).pow 2) (fun t => (pow_pos (den_pos t) 2).ne')

lemma t_drho_abs (t : ℝ) : |t * (drho t / 2)| ≤ 1 / 2 := by
  have h1 : t * (drho t / 2) = -(2 * t ^ 4 / (1 + t ^ 4) ^ 2) := by
    unfold drho
    field_simp
    ring
  rw [h1, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos (den_pos t) 2)]
  nlinarith [sq_nonneg (1 - t ^ 4)]

lemma mem_u (t : ℝ) : Memℓp (fun n : ℕ => t * rho t ^ n) 2 := by
  by_cases ht : t = 0
  · subst ht
    have : (fun n : ℕ => (0 : ℝ) * rho 0 ^ n) = 0 := by
      funext n
      simp
    rw [this]
    exact zero_memℓp
  · apply Memℓp.const_mul
    apply memℓp_gen
    have : (fun n : ℕ => ‖rho t ^ n‖ ^ (2 : ℝ≥0∞).toReal) = fun n : ℕ => (rho t ^ 2) ^ n := by
      funext n
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      ring
    rw [this]
    apply summable_geometric_of_lt_one (by positivity)
    have := rho_lt_one ht
    have := rho_pos t
    nlinarith

noncomputable def u (t : ℝ) : L2 := ⟨fun n : ℕ => t * rho t ^ n, mem_u t⟩

lemma u_apply (t : ℝ) (n : ℕ) : u t n = t * rho t ^ n := rfl

/-- squared `H`-norm in closed form -/
lemma normH_sq (t : ℝ) : ‖diag (u t)‖ ^ 2 = t ^ 2 * (1 - rho t ^ 2 / 4)⁻¹ := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (diag (u t))
  have hr : rho t ^ 2 / 4 < 1 := by
    have := rho_le_one t
    have := rho_pos t
    nlinarith
  have h2 := (hasSum_geometric_of_lt_one (r := rho t ^ 2 / 4) (by positivity) hr).mul_left (t ^ 2)
  have h3 : (fun n : ℕ => ‖diag (u t) n‖ ^ (2 : ℝ≥0∞).toReal)
      = fun n : ℕ => t ^ 2 * (rho t ^ 2 / 4) ^ n := by
    funext n
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, diag_apply, u_apply]
    have e1 : rho t ^ 2 / 4 = (rho t * (1 / 2)) ^ 2 := by ring
    rw [e1, ← pow_mul, mul_comm 2 n, pow_mul, mul_pow]
    ring
  rw [h3, ENNReal.toReal_ofNat, Real.rpow_two] at h1
  exact h1.unique h2

/-- squared `V`-norm in closed form -/
lemma normV_sq {t : ℝ} (ht : t ≠ 0) : ‖u t‖ ^ 2 = t ^ 2 * (1 - rho t ^ 2)⁻¹ := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (u t)
  have hr : rho t ^ 2 < 1 := by
    have := rho_lt_one ht
    have := rho_pos t
    nlinarith
  have h2 := (hasSum_geometric_of_lt_one (r := rho t ^ 2) (by positivity) hr).mul_left (t ^ 2)
  have h3 : (fun n : ℕ => ‖u t n‖ ^ (2 : ℝ≥0∞).toReal)
      = fun n : ℕ => t ^ 2 * (rho t ^ 2) ^ n := by
    funext n
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, u_apply]
    ring
  rw [h3, ENNReal.toReal_ofNat, Real.rpow_two] at h1
  exact h1.unique h2

lemma inv_le_normV {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : t⁻¹ ≤ 2 * ‖u t‖ ^ 2 := by
  rw [normV_sq ht0.ne']
  have hr1 := rho_le_one t
  have hr0 := rho_pos t
  have hrl := rho_lt_one ht0.ne'
  have hrg := rho_ge t
  have hpos : 0 < 1 - rho t ^ 2 := by nlinarith
  have hle : 1 - rho t ^ 2 ≤ 2 * t ^ 4 := by
    have : 0 ≤ t ^ 4 := by positivity
    nlinarith
  have h4 : t ^ 4 ≤ t ^ 3 := by
    have : 0 < t ^ 3 := by positivity
    nlinarith
  rw [inv_eq_one_div, ← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ ht0 hpos]
  nlinarith [pow_pos ht0 3]

lemma ac_normH : AbsolutelyContinuousOnInterval (fun t => ‖diag (u t)‖ ^ 2) 0 1 := by
  have h : (fun t => ‖diag (u t)‖ ^ 2) = fun t => t ^ 2 * (1 - rho t ^ 2 / 4)⁻¹ := by
    funext t
    exact normH_sq t
  rw [h]
  have hc : ContDiff ℝ 1 (fun t : ℝ => t ^ 2 * (1 - rho t ^ 2 / 4)⁻¹) := by
    refine (contDiff_id.pow 2).mul ((contDiff_const.sub ((rho_contDiff.pow 2).div_const 4)).inv ?_)
    intro t
    have := rho_le_one t
    have := rho_pos t
    nlinarith
  exact hc.contDiffOn.absolutelyContinuousOnInterval

lemma not_memLp_u : ¬ MemLp u (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  intro h
  have h1 := h.integrable_norm_rpow (by norm_num) (by simp)
  have h2 : Integrable (fun t : ℝ => t⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.mono' (h1.const_mul 2) measurable_inv.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
    have := inv_le_normV ht.1 ht.2
    simpa using this
  have h3 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact h2
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h3 | h3
  · norm_num at h3
  · exact h3 (by simp)

/-! ### Differentiability in `H` (hence in `V'`) by termwise differentiation -/

noncomputable def e (n : ℕ) : L2 := lp.single 2 n (1 : ℝ)

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  unfold e
  rw [lp.norm_single (by norm_num)]
  simp

noncomputable def a (n : ℕ) (t : ℝ) : ℝ := t * (rho t / 2) ^ n

noncomputable def da (n : ℕ) (t : ℝ) : ℝ :=
  1 * (rho t / 2) ^ n + t * (n * (rho t / 2) ^ (n - 1) * (drho t / 2))

lemma a_hasDerivAt (n : ℕ) (t : ℝ) : HasDerivAt (a n) (da n t) t := by
  have h1 : HasDerivAt (fun s => rho s / 2) (drho t / 2) t := (rho_hasDerivAt t).div_const 2
  have h2 : HasDerivAt (fun s => (rho s / 2) ^ n) (n * (rho t / 2) ^ (n - 1) * (drho t / 2)) t :=
    h1.pow n
  exact (hasDerivAt_id t).mul h2

lemma da_bound (n : ℕ) (t : ℝ) : |da n t| ≤ ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
  have hr0 := rho_pos t
  have hr1 := rho_le_one t
  have hb : |rho t / 2| ≤ 1 / 2 := by
    rw [abs_of_pos (by positivity)]
    linarith
  have h1 : |(rho t / 2) ^ n| ≤ (1 / 2 : ℝ) ^ n := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hb n
  have h2 : |t * (↑n * (rho t / 2) ^ (n - 1) * (drho t / 2))| ≤ n * (1 / 2 : ℝ) ^ n := by
    have e1 : t * (↑n * (rho t / 2) ^ (n - 1) * (drho t / 2))
        = ↑n * ((rho t / 2) ^ (n - 1) * (t * (drho t / 2))) := by ring
    rw [e1, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h3 : |rho t / 2| ^ (n - 1) ≤ (1 / 2 : ℝ) ^ (n - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hb _
      have h4 := t_drho_abs t
      have h5 : (1 / 2 : ℝ) ^ n = (1 / 2) ^ (n - 1) * (1 / 2) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [h5]
      gcongr
  unfold da
  calc |1 * (rho t / 2) ^ n + t * (↑n * (rho t / 2) ^ (n - 1) * (drho t / 2))|
      ≤ |1 * (rho t / 2) ^ n| + |t * (↑n * (rho t / 2) ^ (n - 1) * (drho t / 2))| :=
        abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) ^ n + n * (1 / 2 : ℝ) ^ n := by
        rw [one_mul]
        exact add_le_add h1 h2
    _ = ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by ring

lemma summ : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n) := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2) (by norm_num)
  have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine (h1.add h2).congr (fun n => by ring)

lemma da_cont (n : ℕ) : Continuous (da n) := by
  unfold da
  have h1 := rho_contDiff.continuous
  have h2 := drho_cont
  fun_prop

noncomputable def Y (t : ℝ) : L2 := ∑' n, a n t • e n

noncomputable def Y' (t : ℝ) : L2 := ∑' n, da n t • e n

lemma Y_hasDerivAt (t : ℝ) : HasDerivAt Y (Y' t) t := by
  refine hasDerivAt_tsum (u := fun n : ℕ => ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ n)
    (g := fun n s => a n s • e n) (g' := fun n s => da n s • e n) (y₀ := 0) summ
    (fun n y => (a_hasDerivAt n y).smul_const (e n)) (fun n y => ?_) ?_ t
  · rw [norm_smul, norm_e, mul_one]
    exact da_bound n y
  · have : (fun n => a n 0 • e n) = fun _ => (0 : L2) := by
      funext n
      simp [a]
    rw [this]
    exact summable_zero

lemma Y'_cont : Continuous Y' :=
  continuous_tsum (fun n => (da_cont n).smul continuous_const) summ (fun n x => by
    rw [norm_smul, norm_e, mul_one]
    exact da_bound n x)

lemma diag_u_eq (t : ℝ) : diag (u t) = Y t := by
  have h := lp.hasSum_single (p := 2) (by norm_num) (diag (u t))
  rw [← h.tsum_eq]
  unfold Y
  congr 1
  funext n
  rw [single_eq]
  unfold e a
  congr 1
  rw [diag_apply, u_apply, show rho t / 2 = rho t * (1 / 2) by ring, mul_pow]
  ring

/-- the inclusion `H → V'` of the triple, as a continuous linear map -/
noncomputable def Phi : L2 →L[ℝ] StrongDual ℝ L2 :=
  LinearMap.mkContinuous
    { toFun := fun h => (innerSL ℝ h).comp diag
      map_add' := fun x y => by
        ext v
        simp [inner_add_left]
      map_smul' := fun c x => by
        ext v
        simp [inner_smul_left] } 1
    (fun h => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg h) (fun v => ?_)
      calc ‖((innerSL ℝ h).comp diag) v‖ ≤ ‖h‖ * ‖diag v‖ := norm_inner_le_norm h (diag v)
        _ ≤ ‖h‖ * ‖v‖ := by
          gcongr
          exact diag_norm_le v)

lemma Phi_apply (h : L2) : Phi h = (innerSL ℝ h).comp diag := rfl

end OMA.P462093

open MeasureTheory Set OMA.P462093 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462093.main) := by
  intro h
  refine not_memLp_u (h L2 L2 diag diag_inj dense_diag dense_J 2 2 (by norm_num) (by norm_num)
    (by norm_num) u ac_normH ⟨fun t => Phi (Y' t), fun t _ => ?_, ?_⟩)
  · have hf : (fun s => (innerSL ℝ (diag (u s))).comp diag) = fun s => Phi (Y s) := by
      funext s
      rw [diag_u_eq]
      rfl
    rw [hf]
    exact ((Phi.hasFDerivAt).comp_hasDerivAt t (Y_hasDerivAt t)).hasDerivWithinAt
  · have hc : Continuous (fun t => Phi (Y' t)) := Phi.continuous.comp Y'_cont
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun x hx => hC x (Ioo_subset_Icc_self hx)))
