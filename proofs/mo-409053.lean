import OMAStatements.S_mo_409053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409053.main := by
  intro K _ _ a0 a1 a2 a3 a4 a5
  rw [Matrix.det_fin_three]
  simp
  ring
