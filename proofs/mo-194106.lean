import OMAStatements.S_mo_194106
open OMA.S_mo_194106
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_194106.main := by
  refine ⟨⟨AddCommGrpCat.adj⟩, Idempotents.DoldKan.equivalence, ⟨?_⟩⟩
  exact (Adjunction.whiskerRight SimplexCategoryᵒᵖ AddCommGrpCat.adj).comp
    Idempotents.DoldKan.equivalence.toAdjunction
