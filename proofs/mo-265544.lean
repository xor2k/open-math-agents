import OMAStatements.S_mo_265544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265544.main := by
  intro p hp
  have := Fact.mk hp
  rw [FiniteField.isSquare_neg_one_iff]
  simp [ZMod.card]
