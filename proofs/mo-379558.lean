import OMAStatements.S_mo_379558

theorem OMA.solution : type_of% @OMA.S_mo_379558.main := by
  intro S N hPrime hBases a ha k r hN _hOdd
  have : Fact N.Prime := ⟨hPrime⟩
  have ha0 : (a : ZMod N) ≠ 0 :=
    fun h => hBases a ha ((ZMod.natCast_eq_zero_iff a N).mp h)
  have hExponent : N - 1 = 2 ^ k * r := by omega
  have hFermat : (a : ZMod N) ^ (2 ^ k * r) = 1 := by
    rw [← hExponent]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have hChain : ∀ j : ℕ, (a : ZMod N) ^ (2 ^ j * r) = 1 →
      (a : ZMod N) ^ r = 1 ∨ ∃ m < j, (a : ZMod N) ^ (2 ^ m * r) = -1 := by
    intro j
    induction j with
    | zero =>
        intro h
        exact Or.inl (by simpa only [pow_zero, one_mul] using h)
    | succ j ih =>
        intro h
        have hSquare : ((a : ZMod N) ^ (2 ^ j * r)) ^ 2 = 1 := by
          rw [← pow_mul, ← mul_right_comm (2 ^ j) 2 r, ← pow_succ]
          exact h
        rcases sq_eq_one_iff.mp hSquare with hOne | hNegOne
        · rcases ih hOne with hFirst | ⟨m, hm, hNeg⟩
          · exact Or.inl hFirst
          · exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, hNeg⟩
        · exact Or.inr ⟨j, Nat.lt_succ_self j, hNegOne⟩
  rcases hChain k hFermat with hFirst | ⟨m, hm, hNegOne⟩
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
      Int.cast_natCast, Int.cast_one, hFirst, sub_self]
  · right
    refine ⟨m, hm, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_pow,
      Int.cast_natCast, Int.cast_one, hNegOne, neg_add_cancel]
