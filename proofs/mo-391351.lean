import OMAStatements.S_mo_391351

namespace OMA.P_mo_391351

open OMA.S_mo_391351 MeasureTheory
open scoped ContDiff

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- The Clifford relations. -/
def Cl (γ : Fin n → S →L[ℂ] S) : Prop := ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0

lemma g_smul (T : S →L[ℂ] S) (r : ℝ) (s : S) : T (r • s) = r • T s :=
  (T.restrictScalars ℝ).map_smul r s

lemma cl_sum (γ : Fin n → S →L[ℂ] S) (h : Cl γ) (H : Fin n → Fin n → S) (hH : ∀ i j, H i j = H j i) :
    ∑ i, ∑ j, γ i (γ j (H i j)) = -∑ i, H i i := by
  have h1 : ∑ i, ∑ j, γ i (γ j (H i j)) = ∑ i, ∑ j, γ j (γ i (H i j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH]
  have h2 : ∑ i, ∑ j, γ i (γ j (H i j)) + ∑ i, ∑ j, γ i (γ j (H i j)) = (-2 : ℝ) • ∑ i, H i i := by
    conv_lhs => rw [h1]; arg 1; rw [← h1]
    rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [h i _ _]
    simp
  have h3 : (2 : ℝ) • ∑ i, ∑ j, γ i (γ j (H i j)) = (2 : ℝ) • -∑ i, H i i := by
    rw [two_smul, h2, smul_neg, neg_smul]
  exact smul_right_injective S (two_ne_zero (α := ℝ)) h3

lemma cliff_sq (γ : Fin n → S →L[ℂ] S) (h : Cl γ) (v : EuclideanSpace ℝ (Fin n)) (s : S) :
    cliff γ v (cliff γ v s) = -(‖v‖ ^ 2 • s) := by
  have h1 := cl_sum γ h (fun i j => (v i * v j) • s) fun i j => by rw [mul_comm]
  have h2 : cliff γ v (cliff γ v s) = ∑ i, ∑ j, γ i (γ j ((v i * v j) • s)) := by
    unfold cliff
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [g_smul, g_smul, g_smul, smul_smul]
  rw [h2, h1, ← Finset.sum_smul, EuclideanSpace.norm_sq_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

lemma cliff_norm (γ : Fin n → S →L[ℂ] S) (h : Cl γ) (hs : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t))
    (v : EuclideanSpace ℝ (Fin n)) (s : S) : ‖cliff γ v s‖ = ‖v‖ * ‖s‖ := by
  have h1 : ∀ s t, inner ℂ (cliff γ v s) t = -inner ℂ s (cliff γ v t) := by
    intro s t
    unfold cliff
    rw [sum_inner, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, hs, Complex.conj_ofReal, mul_neg]
  have h2 : ‖cliff γ v s‖ ^ 2 = (‖v‖ * ‖s‖) ^ 2 := by
    have h3 : inner ℂ (cliff γ v s) (cliff γ v s) = ((‖v‖ ^ 2 : ℝ) : ℂ) * inner ℂ s s := by
      rw [h1, cliff_sq γ h, inner_neg_right, neg_neg, ← Complex.coe_smul, inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
    have h4 : (((‖cliff γ v s‖ ^ 2 : ℝ)) : ℂ) = ((‖v‖ ^ 2 * ‖s‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa using h3
    rw [mul_pow]
    exact Complex.ofReal_injective h4
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h2

lemma grad_coord (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (gradient f z) i = fderiv ℝ f z (EuclideanSpace.single i 1) := by
  have h1 : fderiv ℝ f z (EuclideanSpace.single i 1) = inner ℝ (gradient f z) (EuclideanSpace.single i 1) := by
    rw [gradient, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [h1, EuclideanSpace.inner_single_right]
  simp

lemma comm_eq (γ : Fin n → S →L[ℂ] S) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ψ : EuclideanSpace ℝ (Fin n) → S)
    (z : EuclideanSpace ℝ (Fin n)) (hf : DifferentiableAt ℝ f z) (hψ : DifferentiableAt ℝ ψ z) :
    comm γ f ψ z = cliff γ (gradient f z) (ψ z) := by
  unfold OMA.S_mo_391351.comm dirac cliff
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hf.hasFDerivAt.smul hψ.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f y • ψ y) z (EuclideanSpace.single i 1) =
      f z • fderiv ℝ ψ z (EuclideanSpace.single i 1) + fderiv ℝ f z (EuclideanSpace.single i 1) • ψ z := by
    change fderiv ℝ (f • ψ) z _ = _
    rw [h1]
    rfl
  rw [h2, map_add, g_smul, g_smul, grad_coord, add_sub_cancel_left]

lemma dirac_sq (γ : Fin n → S →L[ℂ] S) (h : Cl γ) (ψ : EuclideanSpace ℝ (Fin n) → S) (hψ : ContDiff ℝ 2 ψ)
    (z : EuclideanSpace ℝ (Fin n)) : dirac γ (dirac γ ψ) z = -Laplacian.laplacian ψ z := by
  have hd : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hd' : DifferentiableAt ℝ (fderiv ℝ ψ) z := (hd.differentiable one_ne_zero) z
  have h1 : ∀ i, fderiv ℝ (dirac γ ψ) z (EuclideanSpace.single i 1) =
      ∑ j, γ j (fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro i
    have h2 : ∀ j ∈ Finset.univ, HasFDerivAt (fun y => γ j (fderiv ℝ ψ y (EuclideanSpace.single j 1)))
        (((γ j).restrictScalars ℝ).comp ((fderiv ℝ (fderiv ℝ ψ) z).flip (EuclideanSpace.single j 1))) z := by
      intro j _
      have h3 : HasFDerivAt (fun y => fderiv ℝ ψ y (EuclideanSpace.single j 1))
          ((fderiv ℝ (fderiv ℝ ψ) z).flip (EuclideanSpace.single j 1)) z := by
        refine (hd'.hasFDerivAt.clm_apply (hasFDerivAt_const _ z)).congr_fderiv ?_
        ext w
        simp
      exact ((γ j).restrictScalars ℝ).hasFDerivAt.comp z h3
    have h4 := (HasFDerivAt.fun_sum h2).fderiv
    change fderiv ℝ (fun y => ∑ j, γ j (fderiv ℝ ψ y (EuclideanSpace.single j 1))) z _ = _
    rw [h4, ContinuousLinearMap.sum_apply]
    rfl
  have hsym : IsSymmSndFDerivAt ℝ ψ z := hψ.contDiffAt.isSymmSndFDerivAt (by simp)
  have h5 := cl_sum γ h (fun i j => fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    fun i j => hsym _ _
  have h6 : dirac γ (dirac γ ψ) z =
      ∑ i, ∑ j, γ i (γ j (fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) := by
    change ∑ i, γ i (fderiv ℝ (dirac γ ψ) z (EuclideanSpace.single i 1)) = _
    exact Finset.sum_congr rfl fun i _ => by rw [h1, map_sum]
  rw [h6, h5, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ (EuclideanSpace.basisFun (Fin n) ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp

lemma grad_norm (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ‖gradient f z‖ = ‖fderiv ℝ f z‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

lemma contr_bound [Nontrivial S] (γ : Fin n → S →L[ℂ] S) (h : Cl γ)
    (hs : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : Contr γ f) (z₀ : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ f z₀‖ ≤ 1 := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hcf : Continuous fun z => ‖fderiv ℝ f z‖ := (hf.continuous_fderiv (by simp)).norm
  have ho : IsOpen {z | 1 < ‖fderiv ℝ f z‖} := isOpen_lt continuous_const hcf
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho z₀ hlt
  let φ : ContDiffBump z₀ := ⟨r / 2, r, by linarith, by linarith⟩
  obtain ⟨s, hs0⟩ := exists_ne (0 : S)
  let ψ : EuclideanSpace ℝ (Fin n) → S := fun z => φ z • s
  have hψ : ContDiff ℝ ∞ ψ := φ.contDiff.smul contDiff_const
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.smul_right
  have e1 : ∀ z, ‖comm γ f ψ z‖ ^ 2 = ‖fderiv ℝ f z‖ ^ 2 * (φ z ^ 2 * ‖s‖ ^ 2) := by
    intro z
    rw [comm_eq γ f ψ z (hf.differentiable (by simp) z) (hψ.differentiable (by simp) z), cliff_norm γ h hs, grad_norm,
      norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  have e2 : ∀ z, ‖ψ z‖ ^ 2 = φ z ^ 2 * ‖s‖ ^ 2 := by
    intro z
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have c2 : Continuous fun z => φ z ^ 2 * ‖s‖ ^ 2 := (φ.continuous.pow 2).mul continuous_const
  have c1 : Continuous fun z => ‖fderiv ℝ f z‖ ^ 2 * (φ z ^ 2 * ‖s‖ ^ 2) := (hcf.pow 2).mul c2
  have k2 : HasCompactSupport fun z => φ z ^ 2 * ‖s‖ ^ 2 := by
    refine φ.hasCompactSupport.mono fun z hz hz0 => hz ?_
    simp only [hz0]
    ring
  have k1 : HasCompactSupport fun z => ‖fderiv ℝ f z‖ ^ 2 * (φ z ^ 2 * ‖s‖ ^ 2) := k2.mul_left
  have i1 := c1.integrable_of_hasCompactSupport (μ := volume) k1
  have i2 := c2.integrable_of_hasCompactSupport (μ := volume) k2
  have h1 := hc ψ hψ hψc
  simp only [e1, e2] at h1
  have h2 : 0 < ∫ z, (‖fderiv ℝ f z‖ ^ 2 * (φ z ^ 2 * ‖s‖ ^ 2) - φ z ^ 2 * ‖s‖ ^ 2) := by
    refine (c1.sub c2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z₀) (k1.sub k2) ?_ ?_
    · intro z
      change 0 ≤ ‖fderiv ℝ f z‖ ^ 2 * (φ z ^ 2 * ‖s‖ ^ 2) - φ z ^ 2 * ‖s‖ ^ 2
      by_cases hz : z ∈ Metric.ball z₀ r
      · have h3 : 1 < ‖fderiv ℝ f z‖ := hb hz
        have h4 : 0 ≤ φ z ^ 2 * ‖s‖ ^ 2 := by positivity
        have h5 : 1 ≤ ‖fderiv ℝ f z‖ ^ 2 := one_le_pow₀ h3.le
        have h6 := mul_le_mul_of_nonneg_right h5 h4
        rw [one_mul] at h6
        exact sub_nonneg.2 h6
      · have h5 : φ z = 0 := φ.zero_of_le_dist (not_lt.1 hz)
        rw [h5]
        simp
    · have h6 : φ z₀ = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by change 0 ≤ r / 2; linarith))
      have h7 : 0 < ‖s‖ := norm_pos_iff.2 hs0
      change ‖fderiv ℝ f z₀‖ ^ 2 * (φ z₀ ^ 2 * ‖s‖ ^ 2) - φ z₀ ^ 2 * ‖s‖ ^ 2 ≠ 0
      rw [h6]
      have h8 : 0 < (‖fderiv ℝ f z₀‖ ^ 2 - 1) * ‖s‖ ^ 2 := mul_pos (by nlinarith) (by positivity)
      intro h9
      linarith
  rw [integral_sub i1 i2] at h2
  linarith

lemma lin_grad (u z : EuclideanSpace ℝ (Fin n)) : gradient (fun w => inner ℝ u w) z = u := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => inner ℝ u w) (InnerProductSpace.toDual ℝ _ u) z :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).hasFDerivAt
  rw [gradient, h1.fderiv, LinearIsometryEquiv.symm_apply_apply]

theorem distance [Nontrivial S] (γ : Fin n → S →L[ℂ] S) (h : Cl γ)
    (hs : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t)) (x y : EuclideanSpace ℝ (Fin n)) :
    IsGreatest {r | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ Contr γ f ∧ r = |f x - f y|} (dist x y) := by
  constructor
  · let u : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have hf : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin n) => inner ℝ u w := contDiff_const.inner ℝ contDiff_id
    refine ⟨fun w => inner ℝ u w, hf, ?_, ?_⟩
    · intro ψ hψ hc
      have e1 : ∀ z, ‖comm γ (fun w => inner ℝ u w) ψ z‖ ^ 2 = ‖u‖ ^ 2 * ‖ψ z‖ ^ 2 := by
        intro z
        rw [comm_eq γ _ ψ z (hf.differentiable (by simp) z) (hψ.differentiable (by simp) z), cliff_norm γ h hs, lin_grad,
          mul_pow]
      simp only [e1]
      rw [integral_const_mul]
      have h1 : 0 ≤ ∫ z, ‖ψ z‖ ^ 2 := integral_nonneg fun z => by positivity
      have h2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
      nlinarith
    · rw [← inner_sub_right, inner_smul_left, real_inner_self_eq_norm_sq, dist_eq_norm]
      by_cases h0 : ‖x - y‖ = 0
      · simp [h0]
      · have : (starRingEnd ℝ) ‖x - y‖⁻¹ * ‖x - y‖ ^ 2 = ‖x - y‖ := by
          rw [conj_trivial]
          field_simp
        rw [this, abs_of_nonneg (norm_nonneg _)]
  · rintro r ⟨f, hf, hc, rfl⟩
    have h1 : LipschitzWith 1 f := by
      refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hf.differentiable (by simp)) fun z => ?_
      exact contr_bound γ h hs f hf hc z
    have h2 := h1.dist_le_mul x y
    rw [Real.dist_eq] at h2
    simpa using h2

lemma two_norm (m : ℂ) (a : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ = ‖m‖ * ‖a 0 - a 1‖ * ‖v‖ := by
  have h1 : ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ ^ 2 = (‖m‖ * ‖a 0 - a 1‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have e0 : (D2 m (mul2 a v) - mul2 a (D2 m v)) 0 = -((starRingEnd ℂ) m * (a 0 - a 1) * v 1) := by
      simp [D2, mul2]
      ring
    have e1 : (D2 m (mul2 a v) - mul2 a (D2 m v)) 1 = m * (a 0 - a 1) * v 0 := by
      simp [D2, mul2]
      ring
    rw [e0, e1, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h1

theorem two_points (m : ℂ) (hm : m ≠ 0) :
    IsGreatest {r | ∃ a : Fin 2 → ℂ, (∀ v, ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ ≤ ‖v‖) ∧ r = ‖a 0 - a 1‖} (1 / ‖m‖) := by
  have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm
  constructor
  · have e : ‖(![((1 / ‖m‖ : ℝ) : ℂ), 0] : Fin 2 → ℂ) 0 - (![((1 / ‖m‖ : ℝ) : ℂ), 0] : Fin 2 → ℂ) 1‖ = 1 / ‖m‖ := by
      rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨![((1 / ‖m‖ : ℝ) : ℂ), 0], fun v => ?_, e.symm⟩
    rw [two_norm, e, mul_one_div_cancel hm'.ne', one_mul]
  · rintro r ⟨a, ha, rfl⟩
    have h1 := ha (EuclideanSpace.single 0 1)
    rw [two_norm, EuclideanSpace.norm_single, norm_one, mul_one] at h1
    rw [le_div_iff₀ hm']
    linarith

end OMA.P_mo_391351

open OMA.P_mo_391351 OMA.S_mo_391351 in
theorem OMA.solution : type_of% @OMA.S_mo_391351.main := by
  refine ⟨?_, two_points⟩
  intro n S _ _ _ _ γ h hs
  exact ⟨fun ψ hψ z => dirac_sq γ h ψ hψ z, fun f ψ z hf hψ => comm_eq γ f ψ z hf hψ, cliff_norm γ h hs, distance γ h hs⟩
