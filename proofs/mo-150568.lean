import OMAStatements.S_mo_150568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150568.main := by
  intro s hs
  exact riemannZeta_ne_zero_of_one_le_re hs
