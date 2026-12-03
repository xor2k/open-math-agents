import OMAStatements.S_mo_253544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  simpa using fourierIntegral_gaussian (b := 1) (by norm_num) (a : ℂ)
