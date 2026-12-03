import OMAStatements.S_mo_275590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275590.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  · intro x y
    constructor
    · simpa using (hasDerivAt_pow 2 x).add_const (y^2)
    · simpa using (hasDerivAt_pow 2 y).const_add (x^2)
  · intro x y r hr h
    by_contra h0
    push Not at h0
    nlinarith
