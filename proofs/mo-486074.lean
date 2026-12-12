import OMAStatements.S_mo_486074

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  constructor
  · intro s t e
    cases s
    cases t
    cases e
    rfl
  · intro b
    constructor
    · rintro ⟨s, rfl⟩
      exact @SymmetricCategory.symmetry C _ _ s
    · intro h
      exact ⟨@SymmetricCategory.mk C _ _ b h, rfl⟩
