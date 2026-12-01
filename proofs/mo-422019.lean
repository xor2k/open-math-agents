import OMAStatements.S_mo_422019

open CategoryTheory OMA.S_mo_422019

theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ W₁ W₂ _ _ _ _
  -- Intersect all homotopical classes containing both given classes.
  let W : MorphismProperty C := fun _ _ f =>
    ∀ V : MorphismProperty C, IsHomotopical V → W₁ ≤ V → W₂ ≤ V → V f
  refine ⟨W, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X V hV _ _
    exact hV.1 X
  · intro X₀ X₁ X₂ X₃ f g h hfg hgh
    have consequences (V : MorphismProperty C) (hV : IsHomotopical V)
        (h₁ : W₁ ≤ V) (h₂ : W₂ ≤ V) : V f ∧ V g ∧ V h ∧ V (f ≫ g ≫ h) :=
      hV.2 f g h (hfg V hV h₁ h₂) (hgh V hV h₁ h₂)
    exact ⟨fun V hV h₁ h₂ => (consequences V hV h₁ h₂).1,
      fun V hV h₁ h₂ => (consequences V hV h₁ h₂).2.1,
      fun V hV h₁ h₂ => (consequences V hV h₁ h₂).2.2.1,
      fun V hV h₁ h₂ => (consequences V hV h₁ h₂).2.2.2⟩
  · intro X Y f hf V _ h₁ _
    exact h₁ f hf
  · intro X Y f hf V _ _ h₂
    exact h₂ f hf
  · intro V hV h₁ h₂ X Y f hf
    exact hf V hV h₁ h₂
