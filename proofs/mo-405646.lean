import OMAStatements.S_mo_405646

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

namespace OMADuality

private theorem swap_coevaluation {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] (A B : C) [ExactPairing A B] :
    (BraidedCategory.exactPairing_swap A B).coevaluation' =
      η_ A B ≫ (β_ A B).hom := by
  change η_ A B ≫ (β_ B A).inv = η_ A B ≫ (β_ A B).hom
  congr 1
  apply (cancel_epi (β_ B A).hom).mp
  rw [Iso.hom_inv_id, SymmetricCategory.symmetry]

end OMADuality

theorem OMA.solution : type_of% @OMA.S_mo_405646.main := by
  intro C _ _ _ X D Y E _ _
  refine ⟨BraidedCategory.exactPairing_swap X D, BraidedCategory.exactPairing_swap Y E,
    OMADuality.swap_coevaluation X D, rfl, OMADuality.swap_coevaluation Y E, rfl, ?_⟩
  intro f g
  change _ ↔
    (𝟙 X ⊗ₘ g) ≫ ((β_ X D).hom ≫ ε_ X D) =
      (f ⊗ₘ 𝟙 E) ≫ ((β_ Y E).hom ≫ ε_ Y E)
  rw [← Category.assoc, ← Category.assoc,
    BraidedCategory.braiding_naturality, BraidedCategory.braiding_naturality,
    Category.assoc, Category.assoc, cancel_epi]
