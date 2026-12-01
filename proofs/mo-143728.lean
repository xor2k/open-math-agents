import OMAStatements.S_mo_143728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143728.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 4)
  have closeCard : Fintype.card {p : ZMod 4 × ZMod 4 // (p.1 - p.2)^2 = 0} = 8 := by
    decide
  have diagonalCard : Fintype.card {p : ZMod 4 × ZMod 4 // p.1 = p.2} = 4 := by
    decide
  have cardEq := Fintype.card_congr e
  rw [closeCard, diagonalCard] at cardEq
  exact (by decide : (8 : ℕ) ≠ 4) cardEq
