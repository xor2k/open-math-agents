import OMAStatements.S_mo_122616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_122616.main := by
  intro a b
  exact ⟨_, _, Nat.gcd_eq_gcd_ab a b⟩
