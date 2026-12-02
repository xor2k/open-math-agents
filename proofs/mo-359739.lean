import OMAStatements.S_mo_359739

open OMA.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => norm_num [u]
  | succ n ih =>
      have hu : 1 ≤ u n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hsquare : 1 ≤ u n ^ 2 := by nlinarith [sq_nonneg (u n - 1)]
      have hstep : u n + 1 / 2 ≤ Real.exp (u n) - 1 := by
        linarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ u n by linarith)]
      rw [Nat.cast_succ, u]
      linarith
