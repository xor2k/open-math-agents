import OMAStatements.S_mo_235588

/-- Splitting the family at an element gives two subfamilies, and every set shattered
by both contributes an additional shattered set by adjoining that element. -/
theorem OMA.solution : type_of% @OMA.S_mo_235588.main := by
  intro n F
  exact Finset.card_le_card_shatterer F
