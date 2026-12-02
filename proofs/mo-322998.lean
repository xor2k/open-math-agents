import OMAStatements.S_mo_322998
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_322998.main := by
  intro R M _ _ _ _ f hf
  rcases LinearMap.bijective_or_eq_zero f with h | h
  · exact h
  · exact absurd h hf
