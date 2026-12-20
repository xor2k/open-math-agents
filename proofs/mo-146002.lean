import OMAStatements.S_mo_146002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146002.main := by
  intro σ R _ p
  exact MvPolynomial.mem_symmetricSubalgebra p
