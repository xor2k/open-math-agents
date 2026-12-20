import OMAStatements.S_mo_373642
import Mathlib

open OMA.S_mo_373642

theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  constructor
  · intro u
    have cancel (v w : List Nat) : coeff u [v, w, w] = coeff u [v] := by
      by_cases hv : v = u <;> by_cases hw : w = u <;>
        simp [coeff, hv, hw]
    exact ⟨cancel [7] a, cancel [13] b⟩
  · decide
