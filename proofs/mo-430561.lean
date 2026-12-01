import OMAStatements.S_mo_430561

theorem OMA.solution : type_of% @OMA.S_mo_430561.main := by
  intro p n hp hn
  rintro ⟨f, hf⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hcard := Fintype.card_le_of_injective f hf
  rw [ZMod.card, ZMod.card] at hcard
  have hlt : p < p ^ n := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right hp.one_lt hn)
  exact (not_le_of_gt hlt) hcard
