import OMAStatements.S_mo_29067

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  obtain ⟨x, hx⟩ := hsurj 0
  obtain ⟨y, hy⟩ := hsurj 1
  have hxy : x ≠ y := by
    intro h
    rw [h, hy] at hx
    exact absurd hx (by decide)
  have hopen : IsOpen ({x} : Set X) := by
    have hpre : f ⁻¹' ({0} : Set ℕ) = {x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hz => hinj (hz.trans hx.symm), fun hz => hz ▸ hx⟩
    rw [← hpre]
    exact (isOpen_discrete _).preimage hf
  have : Nontrivial X := ⟨⟨x, y, hxy⟩⟩
  exact absurd hopen (not_isOpen_singleton x)
