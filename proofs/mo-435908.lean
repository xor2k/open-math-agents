import OMAStatements.S_mo_435908

open OMA.S_mo_435908

private noncomputable def planarProfile (x : ℝ) : ℝ :=
  Real.tanh (x / Real.sqrt 2)

private noncomputable def planarSolution (p : ℝ × ℝ) : ℂ :=
  (planarProfile p.1 : ℂ)

private lemma tanh_hasDerivAt (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have htanh : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  have hcosh := (Real.cosh_pos x).ne'
  have hquot : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2
      = 1 - (Real.sinh x / Real.cosh x) ^ 2 := by
    rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  rw [htanh]
  change HasDerivAt (Real.sinh / Real.cosh) (1 - (Real.sinh x / Real.cosh x) ^ 2) x
  rw [← hquot]
  exact (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh

private lemma planarProfile_hasDerivAt (x : ℝ) :
    HasDerivAt planarProfile ((1 - planarProfile x ^ 2) / Real.sqrt 2) x := by
  have h := (tanh_hasDerivAt (x / Real.sqrt 2)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt 2))
  rw [one_div, ← div_eq_mul_inv] at h
  exact h

private lemma planarSolution_isGLSolution : IsGLSolution planarSolution := by
  constructor
  · unfold planarSolution planarProfile
    simp only [Real.tanh_eq_sinh_div_cosh]
    apply Complex.ofRealCLM.contDiff.comp
    exact (Real.contDiff_sinh.comp (contDiff_fst.div_const _)).div
      (Real.contDiff_cosh.comp (contDiff_fst.div_const _))
      (fun p => (Real.cosh_pos (p.1 / Real.sqrt 2)).ne')
  · intro x y
    have hfirst :
        deriv (fun t : ℝ => planarSolution (t, y)) =
          fun t => (((1 - planarProfile t ^ 2) / Real.sqrt 2 : ℝ) : ℂ) :=
      funext fun t => (planarProfile_hasDerivAt t).ofReal_comp.deriv
    have hsecond :
        HasDerivAt (fun t => (1 - planarProfile t ^ 2) / Real.sqrt 2)
          (-(planarProfile x * (1 - planarProfile x ^ 2))) x := by
      have h := (((planarProfile_hasDerivAt x).pow 2).const_sub 1).div_const (Real.sqrt 2)
      have heq : (-(2 * planarProfile x ^ (2 - 1) *
          ((1 - planarProfile x ^ 2) / Real.sqrt 2))) / Real.sqrt 2 =
          -(planarProfile x * (1 - planarProfile x ^ 2)) := by
        have hs : Real.sqrt 2 ≠ 0 := by positivity
        have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
        simp only [Nat.reduceSub, pow_one]
        field_simp [hs]
        linear_combination (planarProfile x * (1 - planarProfile x ^ 2)) * hsq
      rw [← heq]
      simp only [Nat.cast_ofNat, Pi.pow_apply] at h
      exact h
    have hvertical : deriv (fun t : ℝ => planarSolution (x, t)) = fun _ => 0 :=
      funext fun t => by
        change deriv (fun _ : ℝ => planarSolution (x, 0)) t = 0
        exact deriv_const _ _
    rw [hfirst, hsecond.ofReal_comp.deriv, hvertical, deriv_const, add_zero]
    change -((-(planarProfile x * (1 - planarProfile x ^ 2)) : ℝ) : ℂ) =
      (planarProfile x : ℂ) * (1 - ((‖(planarProfile x : ℂ)‖ : ℝ) : ℂ) ^ 2)
    rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    push_cast
    ring

private lemma planarSolution_zero_iff (p : ℝ × ℝ) : planarSolution p = 0 ↔ p.1 = 0 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [planarSolution, Complex.ofReal_eq_zero, planarProfile, Real.tanh_eq_sinh_div_cosh]
  simp [(Real.cosh_pos (p.1 / Real.sqrt 2)).ne', hs]

private lemma planarSolution_not_radial : ¬ IsRadial planarSolution := by
  rintro ⟨c, d, f, h⟩
  -- A circle of radius greater than the distance to the vertical axis meets both
  -- the zero set and its complement.
  let r : ℝ := |c.1| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  let θ := Real.arccos (-c.1 / r)
  have hcos : Real.cos θ = -c.1 / r := by
    apply Real.cos_arccos
    · rw [le_div_iff₀ hr]
      dsimp [r]
      linarith [le_abs_self c.1]
    · rw [div_le_iff₀ hr]
      dsimp [r]
      linarith [neg_le_abs c.1]
  have hzero : planarSolution (c.1 + r * Real.cos θ, c.2 + r * Real.sin θ) = 0 := by
    apply (planarSolution_zero_iff _).mpr
    dsimp only
    rw [hcos, ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne', add_neg_cancel]
  have hf : f r = 0 :=
    (mul_eq_zero.mp ((h r θ hr.le).symm.trans hzero)).resolve_right (Complex.exp_ne_zero _)
  have hx : c.1 + r * Real.cos 0 = 0 :=
    (planarSolution_zero_iff _).mp (by rw [h r 0 hr.le, hf, zero_mul])
  rw [Real.cos_zero, mul_one] at hx
  dsimp [r] at hx
  linarith [neg_le_abs c.1]

theorem OMA.solution : type_of% @OMA.S_mo_435908.main := by
  exact ⟨planarSolution, planarSolution_isGLSolution, planarSolution_not_radial⟩
