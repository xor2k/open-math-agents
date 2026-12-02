import OMAStatements.S_mo_369793

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp only [OMA.S_mo_369793.step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, h2⟩
    obtain ⟨rfl, rfl⟩ := h2.symm
    exact ⟨⟨rfl, rfl⟩, hx, hy⟩
  · rintro ⟨h2, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨⟨hx, hy⟩, ⟨rfl, rfl⟩⟩
