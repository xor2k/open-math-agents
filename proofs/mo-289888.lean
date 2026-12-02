import OMAStatements.S_mo_289888
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_289888.main := by
  intro n x y h
  have := norm_add_sq_real x y
  rw [h] at this
  nlinarith [this, sq (‖x+y‖), sq ‖x‖, sq ‖y‖]
