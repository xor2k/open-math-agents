import OMAStatements.S_mo_334058
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp
  · exact MemLp.zero
  · intro h
    rw [memLp_const_iff (by norm_num) (by norm_num)] at h
    simp at h
