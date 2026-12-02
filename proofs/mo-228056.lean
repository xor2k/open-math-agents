import OMAStatements.S_mo_228056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, rfl | rfl, h⟩
    · left
      intro i
      simpa using h i
    · right
      intro i
      simpa using h i
  · rintro (h | h)
    · refine ⟨0, Or.inl rfl, fun i => ?_⟩
      simpa using h i
    · refine ⟨1, Or.inr rfl, fun i => ?_⟩
      simpa using h i
