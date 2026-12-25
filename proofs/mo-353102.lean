import OMAStatements.S_mo_353102

theorem OMA.solution : type_of% @OMA.S_mo_353102.main := by
  intro p hp
  refine ⟨?_, ?_⟩
  · intro n hn
    exact sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hval : padicValNat p (p ^ (k + 1)).factorial
          = padicValNat p (p ^ k).factorial + p ^ k := by
        rw [pow_succ, mul_comm]
        exact padicValNat_factorial_mul (p ^ k)
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
      rw [hval]
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [pow_succ, mul_add, mul_add, mul_one]
      linarith [ih]
