import OMAStatements.S_mo_431427

open Polynomial

private theorem derivative_hermite_succ_nsmul (n : ℕ) :
    derivative (hermite (n + 1)) = (n + 1) • hermite n := by
  induction n with
  | zero => simp only [Nat.zero_add, hermite_one, derivative_X, one_nsmul, hermite_zero, map_one]
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul,
      ih, derivative_smul, mul_smul_comm, add_sub_assoc, ← smul_sub, ← hermite_succ n,
      add_nsmul (hermite (n + 1)) (n + 1) 1, one_nsmul, add_comm (hermite (n + 1))]

theorem OMA.solution : type_of% @OMA.S_mo_431427.main := by
  intro n
  have recurrence : hermite (n + 2) = X * hermite (n + 1) - (n + 1) • hermite n := by
    rw [hermite_succ (n + 1), derivative_hermite_succ_nsmul]
  rw [recurrence, derivative_sub, derivative_mul, derivative_X, one_mul, derivative_smul]
