import OMAStatements.S_mo_298883

open OMA.S_mo_298883 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_298883.main := by
  constructor
  · intro A _ x d h
    refine ⟨?_, ?_, ?_⟩
    · intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        calc
          _ = (d * x ^ (n + 1) - x ^ (n + 1) * d) * x +
              x ^ (n + 1) * (d * x - x * d) := by
                rw [pow_succ x (n.succ), sub_mul, mul_sub]
                simp only [mul_assoc, sub_add_sub_cancel]
          _ = _ := by
            rw [ih, h, mul_one, mul_assoc, ← pow_succ, Nat.cast_succ n.succ,
              add_mul, one_mul]
    · change x * (-d) - (-d) * x = 1
      rw [mul_neg, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, h]
    · change (-(-x), -(-d)) = (x, d)
      rw [neg_neg, neg_neg]
  · intro R _
    apply LinearMap.ext
    intro p
    change derivative (X * p) - X * derivative p = p
    rw [derivative_mul, derivative_X, one_mul, add_sub_cancel_right]
