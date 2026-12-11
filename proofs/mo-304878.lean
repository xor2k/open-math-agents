import OMAStatements.S_mo_304878

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA.CubeProof

open OMA.S_mo_304878

noncomputable section

variable {n : ℕ}

private def mass (R : ℝ) (u : Space n → ℝ) : ℝ :=
  ∫ x in cube n R, u x ^ 2

private def gradSq (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2

private def form (R : ℝ) (V u : Space n → ℝ) : ℝ :=
  ∫ x in cube n R, gradSq u x + V x * u x ^ 2

private def quotients (R : ℝ) (V : Space n → ℝ) (B : (Space n → ℝ) → Prop) : Set ℝ :=
  {e | ∃ u, ContDiff ℝ 1 u ∧ B u ∧ 0 < mass R u ∧ e = form R V u / mass R u}

private theorem intg {R : ℝ} {f : Space n → ℝ} (hf : Continuous f) :
    IntegrableOn f (cube n R) :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

private theorem contPartial {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Continuous (fun x => fderiv ℝ u x (Pi.single i 1)) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem gradCont {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (gradSq u) := by
  unfold gradSq
  exact continuous_finsetSum _ (fun i _ => (contPartial hu i).pow 2)

private theorem formCont {V u : Space n → ℝ} (hV : Continuous V) (hu : ContDiff ℝ 1 u) :
    Continuous (fun x => gradSq u x + V x * u x ^ 2) :=
  (gradCont hu).add (hV.mul (hu.continuous.pow 2))

private theorem gradNonneg (u : Space n → ℝ) (x : Space n) : 0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem intLe {R : ℝ} {f g : Space n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ cube n R, f x ≤ g x) :
    (∫ x in cube n R, f x) ≤ ∫ x in cube n R, g x :=
  setIntegral_mono_on (intg hf) (intg hg) measurableSet_Icc h

private theorem lower {R a : ℝ} {V : Space n → ℝ} {B : (Space n → ℝ) → Prop}
    (hV : Continuous V) (ha : ∀ x ∈ cube n R, a ≤ V x) :
    BddBelow (quotients R V B) := by
  refine ⟨a, ?_⟩
  rintro e ⟨u, hu, _, hm, rfl⟩
  apply (le_div_iff₀ hm).2
  have h := intLe (R := R) (continuous_const.mul (hu.continuous.pow 2)) (formCont hV hu)
    (fun x hx => (mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (gradNonneg u x)))
  change (∫ x in cube n R, a * u x ^ 2) ≤ form R V u at h
  simpa only [integral_const_mul, mass] using h

private theorem cubeBounds (R : ℝ) {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R) :
    ∃ a : ℝ, ∀ x ∈ cube n R, a ≤ V x := by
  obtain ⟨a, _, ha⟩ := (isCompact_Icc : IsCompact (cube n R)).exists_isMinOn
    ⟨0, by constructor <;> intro i <;> simpa using hR.le⟩ hV.continuousOn
  exact ⟨V a, ha⟩

private theorem restriction {R : ℝ} {u : Space n → ℝ} (hu : dirichlet R u) :
    periodic R u := by
  classical
  intro x hx i hi
  rw [hu x hx ⟨i, Or.inl hi⟩]
  apply hu
  · constructor <;> intro j
    · by_cases h : j = i
      · subst j
        simpa [hi] using hx.2 i
      · simpa [Function.update_of_ne h] using hx.1 j
    · by_cases h : j = i
      · subst j
        simp
      · simpa [Function.update_of_ne h] using hx.2 j
  · exact ⟨i, Or.inr (Function.update_self i R x)⟩

private def wave (n : ℕ) (k : ℝ) (x : Space n) : ℝ :=
  ∏ i : Fin n, Real.cos (k * x i)

private theorem waveDiff (k : ℝ) : ContDiff ℝ 1 (wave n k) := by
  unfold wave
  have h (i : Fin n) : ContDiff ℝ 1 (fun x : Space n => Real.cos (k * x i)) := by fun_prop
  fun_prop

private theorem endAngle {R : ℝ} (hR : 0 < R) :
    (Real.pi / (2 * R)) * R = Real.pi / 2 := by
  field_simp

private theorem waveBoundary {R : ℝ} (hR : 0 < R) :
    dirichlet R (wave n (Real.pi / (2 * R))) := by
  rintro x _ ⟨i, hi | hi⟩
  all_goals
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, endAngle hR, Real.cos_pi_div_two]

private theorem intProd (R : ℝ) (f : Fin n → ℝ → ℝ) :
    (∫ x in cube n R, ∏ i, f i (x i)) =
      ∏ i, ∫ t in Icc (-R) R, f i t := by
  simp only [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

private theorem trigInt {R : ℝ} (hR : 0 < R) :
    (∫ t in Icc (-R) R, Real.cos ((Real.pi / (2 * R)) * t) ^ 2) = R ∧
    (∫ t in Icc (-R) R, Real.sin ((Real.pi / (2 * R)) * t) ^ 2) = R := by
  let k := Real.pi / (2 * R)
  have hk : 0 < k := by dsimp [k]; positivity
  have h₁ : k * R = Real.pi / 2 := endAngle hR
  have h₂ : k * -R = -(Real.pi / 2) := by rw [mul_neg, h₁]
  have ha : -R ≤ R := by linarith
  constructor
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
    change (∫ t in -R..R, (fun s => Real.cos s ^ 2) (k * t)) = R
    rw [intervalIntegral.integral_comp_mul_left (fun s => Real.cos s ^ 2) hk.ne', h₁, h₂]
    rw [integral_cos_sq]
    simp [Real.cos_pi_div_two, smul_eq_mul]
    rw [← h₁]
    field_simp
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
    change (∫ t in -R..R, (fun s => Real.sin s ^ 2) (k * t)) = R
    rw [intervalIntegral.integral_comp_mul_left (fun s => Real.sin s ^ 2) hk.ne', h₁, h₂]
    rw [integral_sin_sq]
    simp [Real.cos_pi_div_two, smul_eq_mul]
    rw [← h₁]
    field_simp

private theorem waveMass {R : ℝ} (hR : 0 < R) :
    mass R (wave n (Real.pi / (2 * R))) = R ^ n := by
  unfold mass wave
  simp only [← Finset.prod_pow]
  rw [intProd R (fun _ t => Real.cos ((Real.pi / (2 * R)) * t) ^ 2)]
  simp [ (trigInt hR).1]

private theorem wavePartial (k : ℝ) (x : Space n) (i : Fin n) :
    fderiv ℝ (wave n k) x (Pi.single i 1) =
      (∏ j ∈ Finset.univ.erase i, Real.cos (k * x j)) * (-Real.sin (k * x i) * k) := by
  have hd (j : Fin n) := (((hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul k).cos)
  unfold wave
  rw [fderiv_finsetProd (fun j _ => (hd j).differentiableAt)]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [(hd i).fderiv]
    simp
  · intro j _ hj
    rw [(hd j).fderiv]
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem waveKinetic {R : ℝ} (hR : 0 < R) :
    (∫ x in cube n R, gradSq (wave n (Real.pi / (2 * R))) x) =
      (n : ℝ) * (Real.pi / (2 * R)) ^ 2 * R ^ n := by
  let k := Real.pi / (2 * R)
  have hc := waveDiff (n := n) k
  unfold gradSq
  change (∫ x in cube n R, ∑ i : Fin n,
    (fun y => fderiv ℝ (wave n k) y (Pi.single i 1) ^ 2) x) = _
  rw [integral_finsetSum Finset.univ
    (f := fun i y => fderiv ℝ (wave n k) y (Pi.single i 1) ^ 2)
    (fun i _ => intg (R := R) ((contPartial hc i).pow 2))]
  have hi (i : Fin n) :
      (∫ x in cube n R, fderiv ℝ (wave n k) x (Pi.single i 1) ^ 2) = k ^ 2 * R ^ n := by
    let f (j : Fin n) (t : ℝ) := if j = i then Real.sin (k * t) ^ 2 else Real.cos (k * t) ^ 2
    have hpt (x : Space n) :
        fderiv ℝ (wave n k) x (Pi.single i 1) ^ 2 = k ^ 2 * ∏ j, f j (x j) := by
      rw [wavePartial, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [f, if_pos rfl, mul_pow, neg_sq, ← Finset.prod_pow]
      rw [show (∏ j ∈ Finset.univ.erase i, Real.cos (k * x j) ^ 2) =
        ∏ j ∈ Finset.univ.erase i, if j = i then Real.sin (k * x j) ^ 2 else
          Real.cos (k * x j) ^ 2 by
          apply Finset.prod_congr rfl
          intro j hj
          rw [if_neg (Finset.ne_of_mem_erase hj)]]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, intProd]
    have hj (j : Fin n) : (∫ t in Icc (-R) R, f j t) = R := by
      by_cases h : j = i
      · simpa only [f, if_pos h] using (trigInt hR).2
      · simpa only [f, if_neg h] using (trigInt hR).1
    simp [hj]
  change ∑ i : Fin n, (∫ x in cube n R,
    fderiv ℝ (wave n k) x (Pi.single i 1) ^ 2) = _
  simp [hi, mul_assoc, k]

private theorem constMass {R : ℝ} (hR : 0 < R) :
    0 < mass R (fun _ : Space n => 1) := by
  simp only [mass, one_pow, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  change 0 < (volume (cube n R)).toReal
  rw [cube, Real.volume_Icc_pi_toReal (fun _ => show -R ≤ R by linarith)]
  exact Finset.prod_pos fun _ _ => by linarith

private theorem waveAbs (k : ℝ) (x : Space n) : (wave n k x) ^ 2 ≤ 1 := by
  unfold wave
  rw [← Finset.prod_pow]
  apply Finset.prod_le_one
  · intro i _
    positivity
  · intro i _
    nlinarith [Real.sin_sq_add_cos_sq (k * x i), sq_nonneg (Real.sin (k * x i))]

private theorem energyLower {R a : ℝ} {V : Space n → ℝ} {B : (Space n → ℝ) → Prop}
    (hV : Continuous V) (hne : (quotients R V B).Nonempty)
    (ha : ∀ x ∈ cube n R, a ≤ V x) :
    a ≤ energy R V B := by
  apply le_csInf hne
  rintro e ⟨u, hu, _, hm, rfl⟩
  apply (le_div_iff₀ hm).2
  have h := intLe (R := R) (continuous_const.mul (hu.continuous.pow 2)) (formCont hV hu)
    (fun x hx => (mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (gradNonneg u x)))
  change (∫ x in cube n R, a * u x ^ 2) ≤ form R V u at h
  simpa only [integral_const_mul, mass] using h

private theorem energyUpper {R : ℝ} {V u : Space n → ℝ} {B : (Space n → ℝ) → Prop}
    (hV : Continuous V) (hR : 0 < R) (hu : ContDiff ℝ 1 u) (hb : B u)
    (hm : 0 < mass R u) :
    energy R V B ≤ form R V u / mass R u := by
  obtain ⟨a, ha⟩ := cubeBounds R hV hR
  exact csInf_le (lower hV ha) ⟨u, hu, hb, hm, rfl⟩

private theorem waveMem {R : ℝ} {V : Space n → ℝ} (hR : 0 < R) :
    ∃ e, e ∈ quotients R V (dirichlet R) ∧ e ∈ quotients R V (periodic R) ∧
      e ∈ quotients R V (fun _ => True) := by
  have hm : 0 < mass R (wave n (Real.pi / (2 * R))) := by
    rw [waveMass hR]
    positivity
  exact ⟨_, ⟨_, waveDiff _, waveBoundary hR, hm, rfl⟩,
    ⟨_, waveDiff _, restriction (waveBoundary hR), hm, rfl⟩,
    ⟨_, waveDiff _, trivial, hm, rfl⟩⟩

private theorem comparisons {R : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R) :
    energy R V (fun _ => True) ≤ energy R V (periodic R) ∧
      energy R V (periodic R) ≤ energy R V (dirichlet R) := by
  obtain ⟨a, ha⟩ := cubeBounds R hV hR
  obtain ⟨e, hd, hp, _⟩ := waveMem (V := V) hR
  constructor
  · apply le_csInf ⟨e, hp⟩
    rintro y ⟨u, hu, _, hm, rfl⟩
    exact csInf_le (lower hV ha) ⟨u, hu, trivial, hm, rfl⟩
  · apply le_csInf ⟨e, hd⟩
    rintro y ⟨u, hu, hb, hm, rfl⟩
    exact csInf_le (lower hV ha) ⟨u, hu, restriction hb, hm, rfl⟩

private theorem waveForm {R : ℝ} {V : Space n → ℝ} (hR : 0 < R) (hV : Continuous V) :
    form R V (wave n (Real.pi / (2 * R))) =
      (n : ℝ) * (Real.pi / (2 * R)) ^ 2 * R ^ n +
      ∫ x in cube n R, V x * wave n (Real.pi / (2 * R)) x ^ 2 := by
  unfold form
  let w := wave n (Real.pi / (2 * R))
  have hg : IntegrableOn (gradSq w) (cube n R) := intg (gradCont (waveDiff _))
  have hp : IntegrableOn (fun x => V x * w x ^ 2) (cube n R) :=
    intg (hV.mul ((waveDiff _).continuous.pow 2))
  rw [show (∫ x in cube n R, gradSq w x + V x * w x ^ 2) =
    (∫ x in cube n R, gradSq w x) + ∫ x in cube n R, V x * w x ^ 2
    from integral_add hg hp, waveKinetic hR]

private theorem finiteBounds {R a b : ℝ} {V : Space n → ℝ} (hV : Continuous V) (hR : 0 < R)
    (h : ∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) :
    energy R V (periodic R) - energy R V (fun _ => True) ≤ b - a ∧
      energy R V (dirichlet R) - energy R V (fun _ => True) ≤
        (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + (b - a) := by
  obtain ⟨e, _, _, hn⟩ := waveMem (V := V) hR
  have hl := energyLower hV ⟨e, hn⟩ (fun x hx => (h x hx).1)
  have hb (x : Space n) (hx : x ∈ cube n R) := (h x hx).2
  have hp := energyUpper (B := periodic R) hV hR (contDiff_const (c := (1 : ℝ)))
    (by intro x hx i hi; rfl) (constMass (n := n) hR)
  have hp' : form R V (fun _ => 1) ≤ b * mass R (fun _ : Space n => 1) := by
    have hi := intLe (R := R) hV (continuous_const (y := b)) hb
    simpa [form, gradSq, mass, mul_comm] using hi
  have hp'' := hp.trans ((div_le_iff₀ (constMass (n := n) hR)).2 hp')
  let u := wave n (Real.pi / (2 * R))
  have hm : 0 < mass R u := by dsimp [u]; rw [waveMass hR]; positivity
  have hd := energyUpper hV hR (waveDiff _) (waveBoundary hR) hm
  have hv := intLe (R := R) (hV.mul ((waveDiff (n := n) (Real.pi / (2 * R))).continuous.pow 2))
    (continuous_const.mul ((waveDiff (n := n) (Real.pi / (2 * R))).continuous.pow 2))
    (fun x hx => mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _))
  change (∫ x in cube n R, V x * u x ^ 2) ≤ (∫ x in cube n R, b * u x ^ 2) at hv
  rw [integral_const_mul, ← mass] at hv
  have hd' : form R V u ≤ ((n : ℝ) * (Real.pi / (2 * R)) ^ 2 + b) * mass R u := by
    have he := waveForm hR hV
    change form R V u = _ + ∫ x in cube n R, V x * u x ^ 2 at he
    rw [he, ← waveMass (n := n) hR, add_mul]
    exact add_le_add_right hv _
  have hd'' := hd.trans ((div_le_iff₀ hm).2 hd')
  constructor <;> linarith

private theorem cubeBall {R : ℝ} (hR : 0 ≤ R) :
    cube n R = Metric.closedBall (0 : Space n) R := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

private theorem constInt (R c : ℝ) :
    (∫ _ : Space n in cube n R, c) = c * volume.real (cube n R) := by
  rw [setIntegral_const]
  exact mul_comm _ _

private theorem intAdd {R : ℝ} {f g : Space n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in cube n R, f x + g x) =
      (∫ x in cube n R, f x) + ∫ x in cube n R, g x :=
  integral_add (intg hf) (intg hg)

private theorem formLower {R a : ℝ} {V u : Space n → ℝ}
    (hV : Continuous V) (hu : ContDiff ℝ 1 u)
    (h : ∀ x ∈ cube n R, a * u x ^ 2 ≤ V x * u x ^ 2) :
    a * mass R u ≤ form R V u := by
  have hi := intLe (R := R) (continuous_const.mul (hu.continuous.pow 2)) (formCont hV hu)
    (fun x hx => (h x hx).trans (le_add_of_nonneg_left (gradNonneg u x)))
  change (∫ x in cube n R, a * u x ^ 2) ≤ form R V u at hi
  simpa only [integral_const_mul, mass] using hi

private theorem energyForm {R : ℝ} {V u : Space n → ℝ} {B : (Space n → ℝ) → Prop}
    (hV : Continuous V) (hR : 0 < R) (hu : ContDiff ℝ 1 u) (hb : B u) :
    energy R V B * mass R u ≤ form R V u := by
  have hm : 0 ≤ mass R u := integral_nonneg (fun _ => sq_nonneg _)
  rcases hm.eq_or_lt with hz | hp
  · obtain ⟨a, ha⟩ := cubeBounds R hV hR
    have hl := formLower hV hu (fun x hx => mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _))
    simpa [← hz] using hl
  · exact (le_div_iff₀ hp).mp (energyUpper hV hR hu hb hp)

private theorem smallAngle (S δ : ℝ) (hS : 0 ≤ S) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∃ θ : Space n → ℝ, ContDiff ℝ 1 θ ∧
      (∀ x, ‖x‖ ≤ S → θ x = Real.pi / 2) ∧
      (∀ x, T ≤ ‖x‖ → θ x = 0) ∧
      ∀ x, gradSq θ x ≤ δ := by
  let b : ContDiffBump (0 : Space n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let A : Space n → ℝ := fun x => (Real.pi / 2) * b x
  have hA : ContDiff ℝ 1 A := contDiff_const.mul b.contDiff
  have hAc : HasCompactSupport A := b.hasCompactSupport.mul_left
  obtain ⟨C, hC⟩ := ((hA.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hAc.fderiv (𝕜 := ℝ)).norm)
  have hc (x : Space n) : ‖fderiv ℝ A x‖ ≤ C := hC ⟨x, rfl⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  have htend : Tendsto (fun t : ℝ => (n : ℝ) * (C * t⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (n : ℝ))).mul
      (((tendsto_const_nhds (x := C)).mul tendsto_inv_atTop_zero).pow 2)
  obtain ⟨U, hU⟩ := eventually_atTop.1 ((tendsto_order.1 htend).2 _ hδ)
  let T := max U (2 * S + 1)
  have hT : 0 < T := by
    exact (by linarith : 0 < 2 * S + 1).trans_le (le_max_right _ _)
  let θ : Space n → ℝ := fun x => A (T⁻¹ • x)
  have hθ : ContDiff ℝ 1 θ := hA.comp (show ContDiff ℝ 1 (fun x : Space n => T⁻¹ • x) by fun_prop)
  have hs (x : Space n) : ‖T⁻¹ • x‖ = ‖x‖ / T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hT.le), div_eq_mul_inv, mul_comm]
  refine ⟨T, hT, θ, hθ, ?_, ?_, ?_⟩
  · intro x hx
    have hb : T⁻¹ • x ∈ Metric.closedBall (0 : Space n) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, hs, div_le_iff₀ hT]
      change ‖x‖ ≤ 1 / 2 * T
      have hh : 2 * S + 1 ≤ T := le_max_right _ _
      linarith
    simp [θ, A, b.one_of_mem_closedBall hb]
  · intro x hx
    have hb : T⁻¹ • x ∉ Function.support (b : Space n → ℝ) := by
      rw [b.support_eq, Metric.mem_ball, dist_zero_right, hs, not_lt, le_div_iff₀ hT]
      simpa [b] using hx
    simp [θ, A, Function.notMem_support.mp hb]
  · intro x
    have hd := ((hA.differentiable (by simp) (T⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul T⁻¹))
    calc
      gradSq θ x ≤ ∑ _ : Fin n, (C * T⁻¹) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hh : fderiv ℝ θ x (Pi.single i 1) =
            fderiv ℝ A (T⁻¹ • x) (T⁻¹ • Pi.single i 1) := by
          exact congrArg (fun D : Space n →L[ℝ] ℝ => D (Pi.single i 1)) hd.fderiv
        have hv : ‖(Pi.single i 1 : Space n)‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j
          by_cases h : j = i
          · subst j; simp
          · simp [Pi.single_eq_of_ne h]
        have hn : ‖T⁻¹ • (Pi.single i 1 : Space n)‖ ≤ T⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hT.le)]
          simpa using mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hT.le)
        have hnorm := (ContinuousLinearMap.le_opNorm (fderiv ℝ A (T⁻¹ • x))
          (T⁻¹ • Pi.single i 1)).trans
            (mul_le_mul (hc _) hn (norm_nonneg _) hC₀)
        rw [hh]
        apply sq_le_sq.mpr
        rw [← Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC₀ (inv_nonneg.mpr hT.le))]
        exact hnorm
      _ = (n : ℝ) * (C * T⁻¹) ^ 2 := by simp
      _ ≤ δ := (hU T (le_max_left _ _)).le

private theorem splitAt {θ u : Space n → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hu : ContDiff ℝ 1 u) (x : Space n) :
    let v := fun y => Real.sin (θ y) * u y
    let w := fun y => Real.cos (θ y) * u y
    (v x ^ 2 + w x ^ 2 = u x ^ 2) ∧
      (gradSq v x + gradSq w x = gradSq u x + gradSq θ x * u x ^ 2) := by
  dsimp only
  have ht := Real.sin_sq_add_cos_sq (θ x)
  constructor
  · rw [mul_pow, mul_pow, ← add_mul, ht, one_mul]
  · unfold gradSq
    rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd := (hθ.differentiable (by simp) x).hasFDerivAt
    have he := (hu.differentiable (by simp) x).hasFDerivAt
    have h₁ := (hd.sin.mul he).fderiv
    have h₂ := (hd.cos.mul he).fderiv
    change fderiv ℝ (fun y => Real.sin (θ y) * u y) x = _ at h₁
    change fderiv ℝ (fun y => Real.cos (θ y) * u y) x = _ at h₂
    rw [h₁, h₂]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination
      ((fderiv ℝ u x (Pi.single i 1)) ^ 2 +
        (fderiv ℝ θ x (Pi.single i 1)) ^ 2 * u x ^ 2) * ht

private theorem localLower {R S T δ L : ℝ} {V θ : Space n → ℝ}
    (hV : Continuous V) (hR : 0 < R) (hTR : T ≤ R)
    (hθ : ContDiff ℝ 1 θ)
    (hinner : ∀ x, ‖x‖ ≤ S → θ x = Real.pi / 2)
    (houter : ∀ x, T ≤ ‖x‖ → θ x = 0)
    (hgrad : ∀ x, gradSq θ x ≤ δ)
    (hfar : ∀ x : Space n, S < ‖x‖ → L - δ ≤ V x) :
    min (energy R V (dirichlet R)) (L - δ) - δ ≤ energy R V (fun _ => True) := by
  obtain ⟨e, _, _, hne⟩ := waveMem (V := V) hR
  apply le_csInf ⟨e, hne⟩
  rintro a ⟨u, hu, _, hm, rfl⟩
  apply (le_div_iff₀ hm).2
  let v := fun x => Real.sin (θ x) * u x
  let w := fun x => Real.cos (θ x) * u x
  have hv : ContDiff ℝ 1 v := (Real.contDiff_sin.comp hθ).mul hu
  have hw : ContDiff ℝ 1 w := (Real.contDiff_cos.comp hθ).mul hu
  have hb : dirichlet R v := by
    rintro x _ ⟨i, hi | hi⟩
    all_goals
      have hx : R ≤ ‖x‖ := by
        have h := norm_le_pi_norm x i
        simpa [Real.norm_eq_abs, hi, abs_of_pos hR] using h
      simp [v, houter x (hTR.trans hx)]
  have he := energyForm hV hR hv hb
  have hf := formLower (R := R) hV hw (a := L - δ) (fun x _ => by
    by_cases h : ‖x‖ ≤ S
    · simp [w, hinner x h, Real.cos_pi_div_two]
    · exact mul_le_mul_of_nonneg_right (hfar x (lt_of_not_ge h)) (sq_nonneg _))
  have mass_nonneg (f : Space n → ℝ) : 0 ≤ mass R f :=
    integral_nonneg fun _ => sq_nonneg _
  let m := min (energy R V (dirichlet R)) (L - δ)
  have hm' : mass R v + mass R w = mass R u := by
    unfold mass
    have h := intAdd (R := R)
      (f := fun x => v x ^ 2) (g := fun x => w x ^ 2)
      (hv.continuous.pow 2) (hw.continuous.pow 2)
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun x => (splitAt hθ hu x).1)
  have hq : form R V v + form R V w ≤ form R V u + δ * mass R u := by
    unfold form mass
    rw [← intAdd (formCont hV hv) (formCont hV hw), ← integral_const_mul,
      ← intAdd (g := fun x => δ * u x ^ 2) (formCont hV hu)
        (continuous_const.mul (hu.continuous.pow 2))]
    apply intLe ((formCont hV hv).add (formCont hV hw))
      ((formCont hV hu).add (continuous_const.mul (hu.continuous.pow 2)))
    intro x _
    obtain ⟨hs, hk⟩ := splitAt hθ hu x
    change v x ^ 2 + w x ^ 2 = _ at hs
    change gradSq v x + gradSq w x = _ at hk
    have hg := mul_le_mul_of_nonneg_right (hgrad x) (sq_nonneg (u x))
    calc
      (gradSq v x + V x * v x ^ 2) + (gradSq w x + V x * w x ^ 2) =
          gradSq u x + V x * u x ^ 2 + gradSq θ x * u x ^ 2 := by
        linear_combination hk + V x * hs
      _ ≤ _ := add_le_add_right hg _
  have hh : m * mass R u ≤ form R V v + form R V w := by
    rw [← hm', mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (mass_nonneg v)).trans he)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (mass_nonneg w)).trans hf)
  change (m - δ) * mass R u ≤ _
  rw [sub_mul]
  linarith

private theorem farBounds {V : Space n → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (hL : Tendsto V (cocompact (Space n)) (𝓝 L)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ x : Space n, S < ‖x‖ → L - δ ≤ V x ∧ V x ≤ L + δ := by
  have ha := (tendsto_order.1 hL).1 (L - δ) (by linarith)
  have hb := (tendsto_order.1 hL).2 (L + δ) (by linarith)
  have he : {x : Space n | L - δ ≤ V x ∧ V x ≤ L + δ} ∈ cocompact (Space n) :=
    (ha.and hb).mono fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact he (0 : Space n)
  refine ⟨max r 0, le_max_right _ _, fun x hx => hr ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_left r 0).trans_lt hx

private theorem outerUpper {R S L δ C : ℝ} {V : Space n → ℝ}
    (hV : Continuous V) (hR : 0 < R) (hS : 0 ≤ S) (hSR : S ≤ R)
    (hC : 0 ≤ C) (hinside : ∀ x ∈ cube n S, V x ≤ L + δ + C)
    (hfar : ∀ x : Space n, S < ‖x‖ → V x ≤ L + δ) :
    energy R V (dirichlet R) ≤
      L + δ + ((n : ℝ) * (Real.pi / (2 * R)) ^ 2 + C * volume.real (cube n S) / R ^ n) := by
  let k := Real.pi / (2 * R)
  let u := wave n k
  let p : Space n → ℝ := (cube n S).indicator (fun _ => C)
  let q : Space n → ℝ := fun x => (L + δ) * u x ^ 2
  have hu : ContDiff ℝ 1 u := waveDiff _
  have hm : mass R u = R ^ n := waveMass hR
  have hsub : cube n S ⊆ cube n R := by
    rw [cubeBall hS, cubeBall hR.le]
    exact Metric.closedBall_subset_closedBall hSR
  have hp : IntegrableOn p (cube n R) := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    change Integrable (fun _ : Space n => C) ((volume.restrict (cube n R)).restrict (cube n S))
    rw [Measure.restrict_restrict (show MeasurableSet (cube n S) from measurableSet_Icc),
      Set.inter_eq_left.mpr hsub]
    exact intg continuous_const
  have hq : IntegrableOn q (cube n R) := intg (continuous_const.mul (hu.continuous.pow 2))
  have hi := setIntegral_mono_on (intg (hV.mul (hu.continuous.pow 2))) (hq.add hp)
    (s := cube n R) measurableSet_Icc (fun x _ => by
      change V x * u x ^ 2 ≤ q x + p x
      by_cases hx : x ∈ cube n S
      · rw [show p x = C from indicator_of_mem hx _]
        have hv := mul_le_mul_of_nonneg_right (hinside x hx) (sq_nonneg (u x))
        have hw := mul_le_mul_of_nonneg_left (waveAbs k x) hC
        dsimp [q, u] at *
        nlinarith
      · rw [show p x = 0 from indicator_of_notMem hx _, add_zero]
        have hnorm : S < ‖x‖ := by
          simpa [cubeBall hS, Metric.mem_closedBall, dist_zero_right] using hx
        exact mul_le_mul_of_nonneg_right (hfar x hnorm) (sq_nonneg _))
  have hpi : (∫ x in cube n R, p x) = C * volume.real (cube n S) := by
    rw [show (∫ x in cube n R, p x) = ∫ _ : Space n in cube n R ∩ cube n S, C
      from setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub, constInt]
  change (∫ x in cube n R, V x * u x ^ 2) ≤ ∫ x in cube n R, q x + p x at hi
  rw [integral_add hq hp, hpi] at hi
  have hqi : (∫ x in cube n R, q x) = (L + δ) * R ^ n := by
    rw [show (∫ x in cube n R, q x) = (L + δ) * mass R u from integral_const_mul _ _, hm]
  rw [hqi] at hi
  have hpos : 0 < R ^ n := pow_pos hR _
  refine (energyUpper hV hR hu (waveBoundary hR) (hm ▸ hpos)).trans ((div_le_iff₀ (hm ▸ hpos)).2 ?_)
  rw [waveForm hR hV, hm, add_mul, add_mul, add_mul, div_mul_cancel₀ _ hpos.ne']
  change (n : ℝ) * k ^ 2 * R ^ n + (∫ x in cube n R, V x * u x ^ 2) ≤ _
  linarith

private theorem differenceLimit (hn : 0 < n) {V : Space n → ℝ} (hV : Continuous V)
    (L : ℝ) (hL : Tendsto V (cocompact (Space n)) (𝓝 L)) :
    Tendsto (fun R => energy R V (dirichlet R) - energy R V (fun _ => True))
      atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h := comparisons hV hR
    exact hl.trans_le (sub_nonneg.mpr (h.1.trans h.2))
  · intro ε hε
    let δ := ε / 5
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨S, hS, hfar⟩ := farBounds hδ hL
    obtain ⟨T, hT, θ, hθ, hin, hout, hgrad⟩ := smallAngle (n := n) S δ hS hδ
    have hne : (cube n S).Nonempty := by
      rw [cubeBall hS]
      exact ⟨0, Metric.mem_closedBall_self hS⟩
    obtain ⟨z, _, hz⟩ := (isCompact_Icc : IsCompact (cube n S)).exists_isMaxOn hne hV.continuousOn
    let C := max 0 (V z - (L + δ))
    have hC : 0 ≤ C := le_max_left _ _
    have hinside (x : Space n) (hx : x ∈ cube n S) : V x ≤ L + δ + C := by
      have h : V x ≤ V z := hz hx
      have hh : V z - (L + δ) ≤ C := le_max_right _ _
      linarith
    have hk : Tendsto (fun R : ℝ => (n : ℝ) * (Real.pi / (2 * R)) ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := Real.pi / 2)).mul
        (tendsto_inv_atTop_zero (𝕜 := ℝ))
      simpa [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
        (tendsto_const_nhds (x := (n : ℝ))).mul (h.pow 2)
    have hv : Tendsto (fun R : ℝ => C * volume.real (cube n S) / R ^ n) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop hn.ne')
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C * volume.real (cube n S))).mul h
    have hsmall := (tendsto_order.1 (by simpa using hk.add hv : Tendsto
      (fun R : ℝ => (n : ℝ) * (Real.pi / (2 * R)) ^ 2 + C * volume.real (cube n S) / R ^ n)
      atTop (𝓝 (0 : ℝ)))).2 δ hδ
    filter_upwards [eventually_ge_atTop T, eventually_ge_atTop S, hsmall] with R hTR hSR hs
    have hR := hT.trans_le hTR
    have hl := localLower hV hR hTR hθ hin hout hgrad (fun x hx => (hfar x hx).1)
    have hh := outerUpper hV hR hS hSR hC hinside (fun x hx => (hfar x hx).2)
    have hh' : energy R V (dirichlet R) ≤ L + 2 * δ := by linarith
    rcases le_total (energy R V (dirichlet R)) (L - δ) with h | h
    · rw [min_eq_left h] at hl
      dsimp [δ] at *
      linarith
    · rw [min_eq_right h] at hl
      dsimp [δ] at *
      linarith

end
end OMA.CubeProof

open OMA.CubeProof in
theorem OMA.solution : type_of% @OMA.S_mo_304878.main := by
  intro n hn V hV
  dsimp only
  exact ⟨fun _ hR => comparisons hV hR,
    fun _ _ _ hR h => finiteBounds hV hR h,
    fun L hL => differenceLimit hn hV L hL⟩
