import OMAStatements.S_mo_280908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d h1 h2 h3 h4
  have e1 : a - c ≠ 0 := sub_ne_zero.mpr h1
  have e2 : b - d ≠ 0 := sub_ne_zero.mpr h2
  have e3 : a - d ≠ 0 := sub_ne_zero.mpr h3
  have e4 : b - c ≠ 0 := sub_ne_zero.mpr h4
  have e5 : b - d ≠ 0 := e2
  unfold OMA.S_mo_280908.cr
  field_simp
