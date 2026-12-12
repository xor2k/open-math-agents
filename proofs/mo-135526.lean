import OMAStatements.S_mo_135526
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_135526

theorem OMA.solution : type_of% @OMA.S_mo_135526.main := by
  intro n x y
  induction n with
  | zero =>
    simp [hermitePoly, Nat.factorial]
    <;> ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, hermitePoly.eq_3 x n,
      hermitePoly.eq_3 y n, Nat.factorial_succ, Nat.cast_mul]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
    <;> ring
