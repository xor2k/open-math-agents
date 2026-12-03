import OMAStatements.S_mo_201827

open OMA.S_mo_201827

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  simp only [← le_sub_iff_add_le, abs_le]
  constructor
  · rintro ⟨⟨_, hx⟩, ⟨hxt, _⟩⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
