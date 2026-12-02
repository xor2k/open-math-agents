import OMAStatements.S_mo_76941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    by_contra hc
    have := h (n-1) (by omega)
    rw [show n - 1 + 1 = n by omega, Nat.mod_self] at this
    omega
  · intro he i hi
    rcases Nat.lt_or_ge (i+1) n with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show i + 1 = n by omega, Nat.mod_self]; omega
