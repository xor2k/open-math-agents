import OMAStatements.S_mo_306067
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_306067.main := by
  intro M X Y _ _ _ m u D _ F
  refine ⟨?_, ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id]
    exact congrArg (fun f => F.map f) (by ext x; rfl)
  · rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun f => F.map f) (by ext x; rfl)
  · rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun f => F.map f) (by ext x; rfl)
