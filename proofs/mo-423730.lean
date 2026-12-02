import OMAStatements.S_mo_423730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R _ D E c hcD hcE hcomm a b d
  simp only [OMA.S_mo_423730.bracket, map_mul, Derivation.leibniz, map_sub, smul_eq_mul, hcD, hcE, hcomm]
  ring
