import OMAStatements.S_mo_241493

open OMA.S_mo_241493

theorem OMA.solution : type_of% @OMA.S_mo_241493.main := by
  refine ⟨?_, ?_⟩
  · intro R B C B₁ B₂ C₁ C₂ C₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P P₁ P₂ e₁ e₂ r₁ r₂ z t₁ t₂ j _ hP h1 h2 ht1 ht2 hex
    have agree : r₁ t₁ = r₂ t₂ := by
      have : r₁ t₁ - r₂ t₂ = 0 := by
        apply hP
        rw [map_sub, LinearMap.sub_apply, h1, h2, ht1, ht2, sub_self]
      exact sub_eq_zero.1 this
    refine ⟨agree, ?_⟩
    have : (t₁, t₂) ∈ Set.range j := by
      apply (hex (t₁, t₂)).1
      simp [agree]
    exact this
  · rintro ⟨ε, h1, h2, h3⟩
    rw [h2, h1] at h3
    rcases Int.units_eq_one_or (ε 0) with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
