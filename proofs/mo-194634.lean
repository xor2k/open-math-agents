import OMAStatements.S_mo_194634
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun y => -φ y) (-d) x := h.neg
  have h2 := (h1.exp).const_mul c
  exact h2.congr_deriv (by ring)
