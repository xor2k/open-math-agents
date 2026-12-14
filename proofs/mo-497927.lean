import OMAStatements.S_mo_497927

theorem OMA.solution : type_of% @OMA.S_mo_497927.main := by
  intro x hx
  have hθ := Chebyshev.theta_le_log4_mul_x (le_trans zero_le_one hx)
  linarith only [hθ, Chebyshev.psi_sub_theta_le hx]
