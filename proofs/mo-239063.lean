import OMAStatements.S_mo_239063

open OMA.S_mo_239063

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  have deriv_pow_succ (n : ℕ) :
      D (x ^ (n + 1)) = ((n + 1 : ℕ) : A) * (x ^ n * D x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change D (x ^ ((n + 1) + 1)) =
        (((n + 1) + 1 : ℕ) : A) * (x ^ (n + 1) * D x)
      rw [pow_succ x (n + 1), D.leibniz, ih]
      simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ x n]
      ring
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  cases p with
  | zero => simp
  | succ n => rw [deriv_pow_succ n, hp, zero_mul]
