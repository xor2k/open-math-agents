import OMAStatements.S_mo_42003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42003.main := by
  refine ⟨fun h => by ring, ⟨by norm_num, by decide⟩, ?_, ?_⟩
  · norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num⟩
