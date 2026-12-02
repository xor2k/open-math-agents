import OMAStatements.S_mo_199898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199898.main := by
  intro N χ s hs
  exact DirichletCharacter.LSeries_eulerProduct_tprod χ hs
