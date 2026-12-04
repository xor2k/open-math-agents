import OMAStatements.S_mo_405646
open OMA.S_mo_405646
open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_405646.main := by
  intro C _ _ _ X D Y E _ _
  let p : ExactPairing D X := BraidedCategory.exactPairing_swap X D
  let q : ExactPairing E Y := BraidedCategory.exactPairing_swap Y E
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_⟩
  · change η_ X D ≫ (β_ D X).inv = η_ X D ≫ (β_ X D).hom
    congr 1
    exact (SymmetricCategory.braiding_swap_eq_inv_braiding D X).symm
  · rfl
  · change η_ Y E ≫ (β_ E Y).inv = η_ Y E ≫ (β_ Y E).hom
    congr 1
    exact (SymmetricCategory.braiding_swap_eq_inv_braiding E Y).symm
  · rfl
  · intro f g
    have h₁ : (𝟙 X ⊗ₘ g) ≫ (β_ X D).hom = (β_ X E).hom ≫ (g ⊗ₘ 𝟙 X) := by
      exact BraidedCategory.braiding_naturality (𝟙 X) g
    have h₂ : (f ⊗ₘ 𝟙 E) ≫ (β_ Y E).hom = (β_ X E).hom ≫ (𝟙 E ⊗ₘ f) := by
      exact BraidedCategory.braiding_naturality f (𝟙 E)
    change _ ↔ (𝟙 X ⊗ₘ g) ≫ (β_ X D).hom ≫ ε_ X D =
      (f ⊗ₘ 𝟙 E) ≫ (β_ Y E).hom ≫ ε_ Y E
    rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc (f ⊗ₘ 𝟙 E), h₂, Category.assoc]
    exact ⟨congrArg ((β_ X E).hom ≫ ·), (cancel_epi (β_ X E).hom).mp⟩
