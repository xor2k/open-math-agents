import OMAStatements.S_mo_433288

namespace OMA.P_mo_433288

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def form (T : E →ₗ[ℂ] E) (x : E) : ℂ :=
  ⟪x, T x⟫_ℂ

private lemma form_smul (T : E →ₗ[ℂ] E) (c : ℂ) (x : E) :
    form T (c • x) = (‖c‖ ^ 2 : ℝ) • form T x := by
  simp only [form, map_smul, inner_smul_left, inner_smul_right, Complex.real_smul]
  rw [← mul_assoc, Complex.mul_conj', Complex.ofReal_pow]

private lemma norm_normalize (x : E) (hx : x ≠ 0) :
    ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- A phase can make the sum of the two cross terms real. -/
private lemma exists_real_cross (C D : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c * C + star c * D).im = 0 := by
  obtain ⟨c, hc, h⟩ := Complex.exists_norm_eq_mul_self (C - star D)
  refine ⟨c, hc, ?_⟩
  have him := congrArg Complex.im h
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination -him

/-- A unit vector takes every value on the segment between two values of the form. -/
private lemma convex_form_range [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    Convex ℝ (form T '' Metric.sphere (0 : E) 1) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  rw [Metric.mem_sphere, dist_zero_right] at hx hy
  by_cases he : form T x = form T y
  · exact ⟨x, by simpa using hx, by rw [← he, ← add_smul, hab, one_smul]⟩
  let p := a • form T x + b • form T y
  let d := form T y - form T x
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  -- Subtract the desired value and rotate the line through the endpoints to the real axis.
  let B : E →ₗ[ℂ] E := star d • (T - p • LinearMap.id)
  have hB (w : E) : form B w = star d * (form T w - (‖w‖ ^ 2 : ℝ) • p) := by
    simp only [B, form, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.real_smul,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    ring
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have hdx : form T x - p = -(b : ℂ) * d := by
    simp only [p, d, Complex.real_smul]
    linear_combination -(form T x) * hab'
  have hdy : form T y - p = (a : ℂ) * d := by
    simp only [p, d, Complex.real_smul]
    linear_combination -(form T y) * hab'
  have hstar : star d * d = (‖d‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hBx : form B x = ((-b * ‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [hB, hx, one_pow, one_smul, hdx, ← mul_left_comm, hstar]
    push_cast
    norm_num
  have hBy : form B y = ((a * ‖d‖ ^ 2 : ℝ) : ℂ) := by
    rw [hB, hy, one_pow, one_smul, hdy, ← mul_left_comm, hstar]
    push_cast
    norm_num
  obtain ⟨c, hc, him⟩ := exists_real_cross ⟪x, B y⟫_ℂ ⟪y, B x⟫_ℂ
  let y' := c • y
  have hy' : ‖y'‖ = 1 := by simp [y', norm_smul, hc, hy]
  have hy'T : form T y' = form T y := by simp [y', form_smul, hc]
  have hy'B : form B y' = form B y := by simp [y', form_smul, hc]
  have hcross : (⟪x, B y'⟫_ℂ + ⟪y', B x⟫_ℂ).im = 0 := by
    simpa only [y', map_smul, inner_smul_left, inner_smul_right, Complex.star_def] using him
  let v (t : ℝ) : E := ((1 - t : ℝ) : ℂ) • x + (t : ℂ) • y'
  have hv0 : v 0 = x := by simp [v]
  have hv1 : v 1 = y' := by simp [v]
  have hvIm (t : ℝ) : (form B (v t)).im = 0 := by
    have hsplit : form B (v t) =
        (((1 - t)^2 : ℝ) : ℂ) * form B x + ((t^2 : ℝ) : ℂ) * form B y' +
        (((1 - t) * t : ℝ) : ℂ) * (⟪x, B y'⟫_ℂ + ⟪y', B x⟫_ℂ) := by
      simp only [v, form, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.ofReal_pow, Complex.ofReal_mul, Complex.conj_ofReal]
      ring
    rw [hsplit, hy'B, hBx, hBy]
    rw [Complex.add_im, Complex.add_im, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_im, hcross]
    ring
  let f (t : ℝ) := (form B (v t)).re
  have hf : Continuous f := by
    have hBc : Continuous B := B.continuous_of_finiteDimensional
    unfold f form v
    fun_prop
  have hf0 : f 0 ≤ 0 := by
    change (form B (v 0)).re ≤ 0
    rw [hv0, hBx, Complex.ofReal_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)
  have hf1 : 0 ≤ f 1 := by
    change 0 ≤ (form B (v 1)).re
    rw [hv1, hy'B, hBy, Complex.ofReal_re]
    exact mul_nonneg ha (sq_nonneg _)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ⟨hf0, hf1⟩
  have hzero : form B (v t) = 0 :=
    Complex.ext (by simpa [f] using ht) (by simpa using hvIm t)
  have hvne : v t ≠ 0 := by
    intro hz
    by_cases h : t = 1
    · have : y' = 0 := by simpa [h, hv1] using hz
      simp [this] at hy'
    have hne : ((1 - t : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr (Ne.symm h) : 1 - t ≠ 0)
    let e := ((1 - t : ℝ) : ℂ)⁻¹ * -(t : ℂ)
    have hxy : x = e • y' := calc
      x = ((1 - t : ℝ) : ℂ)⁻¹ • (((1 - t : ℝ) : ℂ) • x) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = ((1 - t : ℝ) : ℂ)⁻¹ • (-((t : ℂ) • y')) := by
        rw [eq_neg_of_add_eq_zero_left hz]
      _ = e • y' := by rw [← neg_smul, smul_smul]
    have hn : ‖e‖ = 1 := by rwa [hxy, norm_smul, hy', mul_one] at hx
    apply he
    rw [hxy, form_smul, hn, one_pow, one_smul, hy'T]
  let k := ((‖v t‖⁻¹ : ℝ) : ℂ)
  have hnorm : ‖k • v t‖ = 1 := norm_normalize _ hvne
  refine ⟨k • v t, by simpa using hnorm, ?_⟩
  change form T (k • v t) = p
  have hzero' : form B (k • v t) = 0 := by rw [form_smul, hzero, smul_zero]
  rw [hB, hnorm, one_pow, one_smul] at hzero'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero').resolve_left (star_ne_zero.mpr hd))

private lemma form_optimum [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E) :
    ∃ x : E, ‖x‖ = 1 ∧
      (∀ y : E, ‖y‖ = 1 → ‖form T x‖ ^ 2 ≤ ‖form T y‖ ^ 2) ∧
      IsGreatest {d : ℝ | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ y : E,
        d * ‖y‖ ^ 2 ≤ (star z * form T y).re} ‖form T x‖ := by
  let := FiniteDimensional.proper ℂ E
  let := NormedSpace.restrictScalars ℝ ℂ E
  let K := form T '' Metric.sphere (0 : E) 1
  have hK : IsCompact K := (isCompact_sphere _ _).image (by
    have hT : Continuous T := T.continuous_of_finiteDimensional
    unfold form
    fun_prop)
  have hne : K.Nonempty :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).image (form T)
  have hconv : Convex ℝ K := convex_form_range T
  obtain ⟨p, hp, hn⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv (0 : ℂ)
  have hmin (q : ℂ) (hq : q ∈ K) : ‖p‖ ≤ ‖q‖ := by
    simp only [zero_sub, norm_neg] at hn
    rw [hn]
    exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨q, hq⟩ : K)
  have hs (q : ℂ) (hq : q ∈ K) : ‖p‖ ^ 2 ≤ (star p * q).re := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hp).mp hn q hq
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      Complex.inner, ← Complex.star_def, mul_comm q] at h
    linarith
  obtain ⟨x, hx, hxp⟩ := hp
  rw [Metric.mem_sphere, dist_zero_right] at hx
  refine ⟨x, hx, ?_, ?_⟩
  · intro y hy
    rw [hxp]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hmin _ ⟨y, by simpa using hy, rfl⟩)
  rw [hxp]
  constructor
  · change ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ y : E, ‖p‖ * ‖y‖ ^ 2 ≤ (star z * form T y).re
    by_cases h : p = 0
    · exact ⟨0, by simp, by simp [h]⟩
    have hpn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr h
    let z := ((‖p‖⁻¹ : ℝ) : ℂ) * p
    have hz : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact inv_mul_cancel₀ hpn
    have hsz (w : E) (hw : ‖w‖ = 1) : ‖p‖ ≤ (star z * form T w).re := calc
      ‖p‖ = ‖p‖⁻¹ * ‖p‖ ^ 2 := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hpn, one_mul]
      _ ≤ ‖p‖⁻¹ * (star p * form T w).re :=
        mul_le_mul_of_nonneg_left (hs _ ⟨w, by simpa using hw, rfl⟩) (by positivity)
      _ = _ := by
        simp only [z, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc,
          Complex.re_ofReal_mul]
    refine ⟨z, hz.le, fun y => ?_⟩
    by_cases hy : y = 0
    · simp [hy, form]
    let w := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hw : ‖w‖ = 1 := norm_normalize y hy
    have hy' : y = (‖y‖ : ℂ) • w := by
      dsimp only [w]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),
        Complex.ofReal_one, one_smul]
    have hform := congrArg (form T) hy'
    rw [form_smul T (‖y‖ : ℂ) w, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y)] at hform
    calc
      ‖p‖ * ‖y‖ ^ 2 ≤ (star z * form T w).re * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hsz w hw) (sq_nonneg _)
      _ = (star z * form T y).re := by
        rw [hform, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul, mul_comm]
  · rintro d ⟨z, hz, hzy⟩
    have h := hzy x
    rw [hx, one_pow, mul_one, hxp] at h
    calc
      d ≤ (star z * p).re := h
      _ ≤ ‖star z * p‖ := Complex.re_le_norm _
      _ ≤ ‖p‖ := by
        rw [norm_mul, norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _) hz

end OMA.P_mo_433288

theorem OMA.solution : type_of% @OMA.S_mo_433288.main := by
  intro n _ _ _ A
  exact OMA.P_mo_433288.form_optimum (Matrix.toEuclideanLin A)
