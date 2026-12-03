import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC hle
  have h1 : (n ^ 2 / 2) ^ 2 ≤ (C * Real.sqrt (n ^ 3)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  have h2 : (Real.sqrt (n ^ 3)) ^ 2 = n ^ 3 :=
    Real.sq_sqrt (by positivity)
  rw [mul_pow, h2] at h1
  have hn3 : 0 < n ^ 3 := pow_pos hn 3
  nlinarith
