import OMAStatements.S_mo_398071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_398071.main := by
  intro m n
  ext z
  rw [← Circle.coe_mul, zpow_add]
