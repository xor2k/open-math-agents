import OMAStatements.S_mo_418902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro G V _ _ _ _ rho
  constructor
  · intro h W _ hinv
    exact h W hinv
  · intro h W hinv
    exact h W (Submodule.closed_of_finiteDimensional W) hinv
