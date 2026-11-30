import OMAStatements.S_mo_320844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320844.main := by
  refine ⟨Unit, inferInstance, Unit, (∅ : Set (Unit → Unit)), inferInstance, inferInstance, ?_, ?_⟩
  · intro U _ hne
    obtain ⟨x, _⟩ := hne
    exact x.2.elim
  · intro A _
    refine ⟨fun _ => ∅, fun n => ⟨isClosed_empty, interior_empty⟩, ?_⟩
    ext y
    obtain ⟨_, ⟨x, hx, _⟩⟩ := y
    exact hx.elim
