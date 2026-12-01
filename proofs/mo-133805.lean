import OMAStatements.S_mo_133805

open OMA.S_mo_133805
open scoped ContDiff

noncomputable section

private def cartesianTwist (p : P) : ℝ :=
  expNegInvGlue (1 - ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2))

private def radialTwist (r z : ℝ) : ℝ :=
  expNegInvGlue (1 - (r ^ 2 + z ^ 2))

private theorem radialTwist_deriv_neg {r z : ℝ} (hr : 0 < r)
    (hball : r ^ 2 + z ^ 2 < 1) : deriv (fun t => radialTwist t z) r < 0 := by
  have hglue (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  have harg : HasDerivAt (fun t : ℝ => 1 - (t ^ 2 + z ^ 2)) (-(2 * r)) r := by
    simpa using (((hasDerivAt_id r).pow 2).add_const (z ^ 2)).const_sub 1
  let x := 1 - (r ^ 2 + z ^ 2)
  have hx : 0 < x := sub_pos.mpr hball
  have hderiv : deriv (fun t => radialTwist t z) r =
      (x⁻¹ ^ 2 * expNegInvGlue x) * -(2 * r) := ((hglue x).comp r harg).deriv
  rw [hderiv]
  exact mul_neg_of_pos_of_neg
    (mul_pos (sq_pos_of_ne_zero (inv_ne_zero hx.ne')) (expNegInvGlue.pos_of_pos hx))
    (neg_lt_zero.mpr (mul_pos (by norm_num) hr))

/-- In the sum of the three sectional curvatures, the inverse-radius terms cancel. -/
private theorem scalar_formula (b : F) (r z : ℝ) :
    scal b r z = -((r * deriv (fun t => b t z) r) ^ 2) / 2 := by
  have h110 : G b 1 1 0 = fun t _ => -t⁻¹ := by
    funext t w
    simp [G, C]
  have h020 : G b 0 2 0 = fun _ _ => 0 := by
    funext t w
    simp [G, C, Fin.ext_iff]
  have h121 : G b 1 2 1 = fun _ _ => 0 := by
    funext t w
    simp [G, C, Fin.ext_iff]
  simp only [scal, K, E, h110, h020, h121, Fin.sum_univ_three]
  simp [G, C, Fin.ext_iff, deriv_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_133805.main := by
  refine ⟨cartesianTwist, radialTwist, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cartesianTwist
    fun_prop
  · intro p v hv
    by_cases h₂ : v 2 = 0
    · simp [twist, h₂]
      by_cases h₀ : v 0 = 0
      · have h₁ : v 1 ≠ 0 := by
          intro h₁
          apply hv
          funext i
          fin_cases i <;> assumption
        simpa [h₀] using sq_pos_of_ne_zero h₁
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)
    · unfold twist
      exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_pos_of_ne_zero h₂)
  · intro p
    unfold cartesianTwist radialTwist
    rw [Real.sq_sqrt (by positivity)]
  · intro r z hr hball
    rw [scalar_formula]
    have hderiv := radialTwist_deriv_neg hr hball
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (sq_pos_of_ne_zero (mul_ne_zero hr.ne' hderiv.ne))) (by norm_num)
  · intro p hp v
    rcases hp with hout | haxis
    · have ha : cartesianTwist p = 0 :=
        expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hout)
      simp [twist, ha]
    · obtain ⟨h₀, h₁⟩ :=
        (add_eq_zero_iff_of_nonneg (sq_nonneg (p 0)) (sq_nonneg (p 1))).mp haxis
      simp [twist, sq_eq_zero_iff.mp h₀, sq_eq_zero_iff.mp h₁]
