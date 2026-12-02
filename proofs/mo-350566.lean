import OMAStatements.S_mo_350566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350566.main := by
  intro k p q
  simp only [p, q]
  ring
