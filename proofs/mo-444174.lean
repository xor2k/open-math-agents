import OMAStatements.S_mo_444174

-- For the identity function on [0, 1], the codifferential is constantly -1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444174.main) := by
  intro h
  have hInterval := h 0 1 zero_lt_one (fun x : ℝ => x) contDiff_id
  rw [deriv_id'', intervalIntegral.integral_const] at hInterval
  norm_num [smul_eq_mul] at hInterval
