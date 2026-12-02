import OMAStatements.S_oeis_a211175

open OMA.S_oeis_a211175

theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hFinite
  have hNonempty : primeIndices.Nonempty := ⟨1, by norm_num [primeIndices]⟩
  obtain ⟨last, hLast, hMax⟩ := primeIndices.exists_max_image id hFinite hNonempty
  refine ⟨last, ⟨hLast, fun k hk => hMax k hk⟩, ?_⟩
  ext p
  simp only [row, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, k, _, _, _, hdvd⟩
    by_cases hTwo : p = 2
    · exact Or.inl hTwo
    let : Fact p.Prime := ⟨hp⟩
    have hZero : (k : ZMod p) ^ 2 + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff (k ^ 2 + 1) p).2 hdvd
    have hSquare : (k : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hZero
    have hMod := ZMod.mod_four_ne_three_of_sq_eq_neg_one hSquare
    have hOdd := hp.mod_two_eq_one_iff_ne_two.mpr hTwo
    exact Or.inr ⟨hp, by omega⟩
  · intro hp
    have ⟨hPrime, hMod⟩ : p.Prime ∧ p % 4 ≠ 3 := by
      rcases hp with rfl | ⟨hPrime, hOne⟩
      · norm_num
      · exact ⟨hPrime, by omega⟩
    let : Fact p.Prime := ⟨hPrime⟩
    obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 hMod
    let k := x.val + p * (last + 1)
    have hBound : last < k := by
      have hMul := Nat.le_mul_of_pos_left (last + 1) hPrime.pos
      dsimp [k]
      omega
    have hCast : (k : ZMod p) = x := by
      simp [k, Nat.cast_add, Nat.cast_mul]
    have hDvd : p ∣ k ^ 2 + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).1
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hCast, pow_two, ← hx, neg_add_cancel]
    exact ⟨hPrime, k, hBound, WithTop.coe_lt_top k,
      fun hk => (Nat.not_le_of_lt hBound) (hMax k hk), hDvd⟩
