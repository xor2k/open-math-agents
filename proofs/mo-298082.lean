import OMAStatements.S_mo_298082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c exponent
  have h : c + c - 2 * c = 0 := by ring
  simp [h]
