import OMAStatements.S_mo_242558

open MeasureTheory Set

-- The quadratic antiderivative is adapted from `primitive3_deriv` in oeis-a002107.lean.
private noncomputable def quadraticPrimitive (x : ℝ) :=
  2 / Real.sqrt 3 * Real.arctan ((2 * x + 1) / Real.sqrt 3)

private lemma quadraticPrimitive_deriv (x : ℝ) :
    HasDerivAt quadraticPrimitive (1 / (1 + x + x ^ 2)) x := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hq : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
  have hx := (((hasDerivAt_id x).const_mul 2).add_const 1).div_const (Real.sqrt 3)
  have hd := ((Real.hasDerivAt_arctan _).comp x hx).const_mul (2 / Real.sqrt 3)
  apply hd.congr_deriv
  simp only [id_eq, mul_one]
  field_simp
  nlinarith [hr]

/- The linear and quadratic factors of the denominator give logarithms and an arctangent. -/
theorem OMA.solution : type_of% @OMA.S_mo_242558.main := by
  let F (t : ℝ) :=
    1 / 3 * Real.log (1 + t) - 1 / 6 * Real.log (t ^ 2 - t + 1) +
      quadraticPrimitive (t - 1) / 2
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 + t ^ 3 ≠ 0 := by positivity
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t ^ 3)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div (by fun_prop)
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact hden t ht.1
  have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (1 / (1 + t ^ 3)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have ht₀ := ht.1
    have hl : 1 + t ≠ 0 := by positivity
    have hq : t ^ 2 - t + 1 ≠ 0 := by
      have : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
      exact this.ne'
    have hlinear : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
      (hasDerivAt_id t).const_add 1
    have hquad : HasDerivAt (fun x : ℝ => x ^ 2 - x + 1) (2 * t - 1) t := by
      simpa using (((hasDerivAt_id t).pow 2).sub (hasDerivAt_id t)).add_const 1
    have harctan := (quadraticPrimitive_deriv (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)
    have hF := (((hlinear.log hl).const_mul (1 / 3)).sub
        ((hquad.log hq).const_mul (1 / 6))).add (harctan.div_const 2)
    apply hF.congr_deriv
    rw [show 1 + (t - 1) + (t - 1) ^ 2 = t ^ 2 - t + 1 by ring]
    generalize hq_eq : t ^ 2 - t + 1 = q at hq ⊢
    field_simp [hl, hq, hden t ht₀]
    rw [← hq_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F, quadraticPrimitive, neg_div, one_div, Real.arctan_neg,
    Real.arctan_inv_sqrt_three]
  ring
