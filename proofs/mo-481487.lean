import OMAStatements.S_mo_481487

open OMA.S_mo_481487

private lemma mo481487_sqrt_pos (x : ℝ) : 0 < Real.sqrt (x ^ 2 + 1) :=
  Real.sqrt_pos.2 (by positivity)

private lemma mo481487_sqrt_sq (x : ℝ) :
    Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

private lemma mo481487_sqrt_gt (x : ℝ) : x < Real.sqrt (x ^ 2 + 1) := by
  by_contra! h
  have hpos := mo481487_sqrt_pos x
  have hsq := mo481487_sqrt_sq x
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x + Real.sqrt (x ^ 2 + 1) by linarith)]

private lemma mo481487_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (Real.sqrt (y ^ 2 + 1) + y))
      (1 / Real.sqrt (x ^ 2 + 1)) x := by
  have harg : 0 < Real.sqrt (x ^ 2 + 1) + x := by
    have h := mo481487_sqrt_gt (-x)
    rw [neg_sq] at h
    linarith
  have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by
    simpa [id] using (((hasDerivAt_id x).pow 2).add_const 1)
  have hsqrt := hpoly.sqrt (show x ^ 2 + 1 ≠ 0 by positivity)
  have h := (hsqrt.add (hasDerivAt_id x)).log harg.ne'
  change HasDerivAt (fun y : ℝ => Real.log (Real.sqrt (y ^ 2 + 1) + y))
    ((2 * x / (2 * Real.sqrt (x ^ 2 + 1)) + 1) / (Real.sqrt (x ^ 2 + 1) + x)) x at h
  convert h using 1
  field_simp [harg.ne', (mo481487_sqrt_pos x).ne']
  ring

private lemma mo481487_integral (a : ℝ) :
    (∫ x in (-a)..a, 1 / Real.sqrt (x ^ 2 + 1)) =
      2 * Real.log (Real.sqrt (a ^ 2 + 1) + a) := by
  have hc : Continuous (fun x : ℝ => 1 / Real.sqrt (x ^ 2 + 1)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const).sqrt
      (fun x => (mo481487_sqrt_pos x).ne')
  calc
    _ = Real.log (Real.sqrt (a ^ 2 + 1) + a) -
        Real.log (Real.sqrt ((-a) ^ 2 + 1) + -a) := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => mo481487_deriv x) (hc.intervalIntegrable _ _)
    _ = _ := by
      rw [neg_sq]
      have hmul : (Real.sqrt (a ^ 2 + 1) + a) *
          (Real.sqrt (a ^ 2 + 1) + -a) = 1 := by
        nlinarith [mo481487_sqrt_sq a]
      have hne₁ : Real.sqrt (a ^ 2 + 1) + a ≠ 0 := by
        intro he
        rw [he, zero_mul] at hmul
        norm_num at hmul
      have hne₂ : Real.sqrt (a ^ 2 + 1) + -a ≠ 0 := by
        intro he
        rw [he, mul_zero] at hmul
        norm_num at hmul
      have hlog := Real.log_mul hne₁ hne₂
      rw [hmul, Real.log_one] at hlog
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_481487.main := by
  intro ε hε
  have hε₀ : ε ≠ 0 := hε.ne'
  have hrad : (1 / ε : ℝ) ^ 2 + 1 = 1 + 1 / ε ^ 2 := by
    rw [div_pow, one_pow, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · have hnorm (t : ℝ) : ‖(-ε : ℂ) + (t : ℂ) * Complex.I‖ =
        ε * Real.sqrt ((t / ε) ^ 2 + 1) := by
      rw [Complex.norm_def]
      have hsq : Complex.normSq ((-ε : ℂ) + (t : ℂ) * Complex.I) =
          ε ^ 2 * ((t / ε) ^ 2 + 1) := by
        rw [Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        field_simp [hε₀] <;> ring
      rw [hsq, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    simp only [hnorm, one_div, mul_inv_rev]
    rw [show (fun t : ℝ => (Real.sqrt ((t / ε) ^ 2 + 1))⁻¹ * ε⁻¹) =
        (fun t : ℝ => ε⁻¹ * (Real.sqrt ((t / ε) ^ 2 + 1))⁻¹) by
      funext t
      exact mul_comm _ _]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u : ℝ => (Real.sqrt (u ^ 2 + 1))⁻¹)]
    · simp [smul_eq_mul, hε₀]
    · exact hε₀
  · rw [neg_div, mo481487_integral, hrad]
  · have h := mo481487_sqrt_gt (1 / ε)
    rw [hrad] at h
    have hlt : 2 / ε < Real.sqrt (1 + 1 / ε ^ 2) + 1 / ε := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
      linarith
    have hl := Real.log_lt_log (show 0 < 2 / ε by positivity) hlt
    linarith
