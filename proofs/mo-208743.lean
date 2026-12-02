import OMAStatements.S_mo_208743
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  have := integral_gaussian_Ioi 1
  simpa using this
