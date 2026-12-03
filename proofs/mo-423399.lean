import OMAStatements.S_mo_423399
import Mathlib

open OMA.S_mo_423399

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by
  intro x h hh
  have hh2 : h ^ 2 ≠ 0 := by
    rw [show h ^ 2 = h * h by ring]
    exact mul_ne_zero hh hh
  rw [div_eq_iff hh2]
  ring
