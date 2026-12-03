import OMAStatements.S_mo_75496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75496.main := by
  intro a b p q ha hb h
  exact Real.young_inequality_of_nonneg ha hb h
