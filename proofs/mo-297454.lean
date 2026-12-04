import OMAStatements.S_mo_297454

open OMA.S_mo_297454

theorem OMA.solution : type_of% @OMA.S_mo_297454.main := by
  intro x
  constructor
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc
      _ = (2 * x) / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + x ^ 2)) := by
        rw [← mul_div_assoc 2 x, div_mul_div_comm, mul_one]
      _ = _ := by rw [← pow_two, Real.sq_sqrt (by positivity)]
  · let t := Real.arctan x
    change (t : ℂ) = _
    have hs : Real.sin t = x * Real.cos t := by
      dsimp [t]
      rw [Real.sin_arctan, Real.cos_arctan, ← mul_div_assoc, mul_one]
    have hden : 1 - (x : ℂ) * Complex.I ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp [Complex.sub_re, Complex.mul_re] at hre
    have hexp : Complex.exp (2 * (t : ℂ) * Complex.I) =
        (1 + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I) := by
      rw [show 2 * (t : ℂ) * Complex.I =
          (t : ℂ) * Complex.I - (-((t : ℂ) * Complex.I)) by ring, Complex.exp_sub]
      apply (div_eq_div_iff (Complex.exp_ne_zero _) hden).2
      rw [show -((t : ℂ) * Complex.I) = (-(t : ℂ)) * Complex.I by ring]
      simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hs, Complex.ofReal_mul]
      ring
    have him : (2 * (t : ℂ) * Complex.I).im = 2 * t := by
      simp [Complex.mul_im, Complex.mul_re]
    have hlo : -Real.pi < (2 * (t : ℂ) * Complex.I).im := by
      rw [him]
      have h : -(Real.pi / 2) < t := Real.neg_pi_div_two_lt_arctan x
      linarith
    have hhi : (2 * (t : ℂ) * Complex.I).im ≤ Real.pi := by
      rw [him]
      have h : t < Real.pi / 2 := Real.arctan_lt_pi_div_two x
      linarith
    rw [← hexp, Complex.log_exp hlo hhi]
    calc
      (t : ℂ) = -(t : ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = -Complex.I / 2 * (2 * (t : ℂ) * Complex.I) := by ring
