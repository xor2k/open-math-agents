import OMAStatements.S_mo_405249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · exact (((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)).pow 2).congr_deriv
      (by simp; ring)
  · exact (((hasDerivAt_id x).sub_const (c * t)).pow 2).congr_deriv
      (by simp)
