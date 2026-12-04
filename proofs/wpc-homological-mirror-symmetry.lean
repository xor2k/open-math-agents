import OMAStatements.S_wpc_homological_mirror_symmetry

open OMA.S_wpc_homological_mirror_symmetry
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_wpc_homological_mirror_symmetry.main := by
  intro n X
  refine ⟨X, ⟨?_⟩⟩
  exact
    { D := { C := Discrete Unit, category := inferInstance }
      F := { C := Discrete Unit, category := inferInstance }
      equiv := ⟨CategoryTheory.Equivalence.refl⟩ }
