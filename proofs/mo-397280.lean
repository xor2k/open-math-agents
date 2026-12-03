import OMAStatements.S_mo_397280
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hx n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (θ n + x n / 2)) ^ 2 := sq_nonneg _
    have hsin_le_one : Real.sin (Real.pi * (θ n + x n / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    rw [hx n]
    constructor
    · linarith [ih.1, show (1 / 4 : ℝ) ^ (n + 1) * (x 0 - 1 / 75) = (1 / 4 : ℝ) ^ n * (x 0 - 1 / 75) / 4 by ring]
    · linarith [ih.2, show (1 / 4 : ℝ) ^ (n + 1) * (x 0 - 101 / 75) = (1 / 4 : ℝ) ^ n * (x 0 - 101 / 75) / 4 by ring]
