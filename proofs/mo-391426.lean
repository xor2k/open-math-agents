import OMAStatements.S_mo_391426

/-- A size-k edge set is a matching exactly when both endpoint images have size k. -/
theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard k E, ?_⟩
  · intro S
    rw [S_mo_391426.enumerate, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSE, hcard⟩, hleft, hright⟩
      exact ⟨hSE, hcard, Finset.card_image_iff.mp (hleft.trans hcard.symm),
        Finset.card_image_iff.mp (hright.trans hcard.symm)⟩
    · rintro ⟨hSE, hcard, hleft, hright⟩
      exact ⟨⟨hSE, hcard⟩, (Finset.card_image_iff.mpr hleft).trans hcard,
        (Finset.card_image_iff.mpr hright).trans hcard⟩
  · have hedge : E.card ≤ n ^ 2 := by
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using E.card_le_univ
    calc
      (E.powersetCard k).card = E.card.choose k := Finset.card_powersetCard k E
      -- The binomial bound is adapted from `exists_good` in proofs/erdos-129.lean.
      _ ≤ E.card ^ k := Nat.choose_le_pow E.card k
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hedge k
      _ = n ^ (2 * k) := (pow_mul n 2 k).symm
