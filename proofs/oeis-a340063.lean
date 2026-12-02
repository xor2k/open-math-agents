import OMAStatements.S_oeis_a340063
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  rintro h
  obtain ⟨a, ⟨_, _, h1, _⟩, _, hr⟩ := h
  have : a 1 ∈ Set.range a := ⟨1, rfl⟩
  rw [hr, h1] at this
  simp at this
