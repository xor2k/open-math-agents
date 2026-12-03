import OMAStatements.S_mo_266356

theorem OMA.solution : type_of% @OMA.S_mo_266356.main := by
  intro V E incident color h
  refine ⟨fun v => h v 0, fun v => ?_⟩
  rcases h v 1 with ⟨e₁, ⟨hi₁, hc₁⟩, hu₁⟩
  rcases h v 2 with ⟨e₂, ⟨hi₂, hc₂⟩, hu₂⟩
  refine ⟨e₁, e₂, ?_, hi₁, hi₂, ?_⟩
  · intro heq
    have : (1 : Fin 3) = 2 := hc₁.symm.trans (heq ▸ hc₂)
    exact absurd this (by decide)
  · intro e
    constructor
    · rintro ⟨hi, hc⟩
      have h12 : color e = 1 ∨ color e = 2 := by
        have hlt := (color e).isLt
        omega
      rcases h12 with hc' | hc'
      · exact Or.inl (hu₁ e ⟨hi, hc'⟩)
      · exact Or.inr (hu₂ e ⟨hi, hc'⟩)
    · rintro (rfl | rfl)
      · exact ⟨hi₁, hc₁ ▸ (by decide)⟩
      · exact ⟨hi₂, hc₂ ▸ (by decide)⟩
