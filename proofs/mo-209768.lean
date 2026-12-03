import OMAStatements.S_mo_209768

open OMA.S_mo_209768

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ : ℝ => a := by
    funext x
    simp
  constructor
  · intro x
    simp only [hd, deriv_const, zero_div]
  · intro s
    simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hc : Real.sqrt (1 + a ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (by positivity))
    refine ⟨s / Real.sqrt (1 + a ^ 2), div_mul_cancel₀ _ hc, ?_⟩
    intro x hx
    exact (eq_div_iff hc).2 hx
