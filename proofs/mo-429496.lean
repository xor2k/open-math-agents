import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro hmin
    have hle : |x| + |x - 1| ≤ 1 := by
      simpa using hmin 0
    constructor
    · linarith only [hle, neg_le_abs x, neg_le_abs (x - 1)]
    · linarith only [hle, le_abs_self x, le_abs_self (x - 1)]
  · rintro ⟨hx₀, hx₁⟩ z
    have hx : |x| + |x - 1| = 1 := by
      rw [abs_of_nonneg hx₀, abs_of_nonpos (sub_nonpos.mpr hx₁)]
      ring
    rw [hx]
    simpa using abs_sub_le (0 : ℝ) z 1
