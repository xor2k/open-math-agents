import OMAStatements.S_mo_275306

open Real

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have h1 : (-1 : ℝ) < -alpha := by linarith
  have h2 : (-1 : ℝ) < 1 - alpha := by linarith
  rw [integral_rpow (Or.inl h1), integral_rpow (Or.inl h2)]
  have h0_1 : (0 : ℝ) ^ (-alpha + 1) = 0 := Real.zero_rpow (by linarith)
  have h0_2 : (0 : ℝ) ^ (1 - alpha + 1) = 0 := Real.zero_rpow (by linarith)
  rw [h0_1, h0_2, sub_zero, sub_zero]
  have hpow : N * N ^ (-alpha + 1) = N ^ (2 - alpha) := by
    rw [← Real.rpow_one_add' hN.le (by linarith)]
    ring_nf
  have hpow2 : N ^ (1 - alpha + 1) = N ^ (2 - alpha) := by
    ring_nf
  have hexp1 : -alpha + 1 = 1 - alpha := by ring
  have hexp2 : 1 - alpha + 1 = 2 - alpha := by ring
  rw [mul_div_assoc', hpow, hpow2, hexp1, hexp2]
  have hne1 : 1 - alpha ≠ 0 := by linarith
  have hne2 : 2 - alpha ≠ 0 := by linarith
  field_simp
  ring
