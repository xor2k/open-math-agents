import OMAStatements.S_mo_415675

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open OMA.S_mo_415675 (comparison rightSquare)

theorem OMA.solution : type_of% @OMA.S_mo_415675.main := by
  intro C₀ C _ _ D _ E _ Q F _ _
  -- The mate factors the postcomposed unit through the chosen Kan extension unit.
  have criterion : IsIso (comparison Q F) ↔ ∀ X : C₀ ⥤ D,
      (Q.leftKanExtension X ⋙ F).IsLeftKanExtension
        (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine forall_congr' fun X => ?_
    let comparisonApp : Q.leftKanExtension (X ⋙ F) ⟶ Q.leftKanExtension X ⋙ F :=
      (comparison Q F).app X
    change IsIso comparisonApp ↔ _
    refine (isLeftKanExtension_iff_isIso comparisonApp
      (Q.leftKanExtensionUnit (X ⋙ F))
      (whiskerRight (Q.leftKanExtensionUnit X) F ≫ (Functor.associator _ _ _).hom) ?_).symm
    have h :=
      (unit_mateEquiv_symm (Q.lanAdjunction D) (Q.lanAdjunction E) (rightSquare Q F) X).symm
    simp only [lanAdjunction_unit] at h
    exact h
  refine ⟨criterion, ?_⟩
  intro hpointwise hpreserves
  apply criterion.mpr
  intro X
  -- Preservation of the comma-category colimits gives preservation of the Kan extension.
  let : Q.HasPointwiseLeftKanExtension X := hpointwise X
  let : ∀ c : C, PreservesColimit (CostructuredArrow.proj Q c ⋙ X) F := hpreserves X
  exact PreservesLeftKanExtension.preserves (G := F) (Q.leftKanExtension X)
    (Q.leftKanExtensionUnit X)
