import OMAStatements.S_mo_382704
import Mathlib

open OMA.S_mo_382704

theorem OMA.solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨by simp, by simp, ?_, by simp [Module.finrank_self]⟩
  ext x
  simp
