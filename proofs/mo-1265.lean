import OMAStatements.S_mo_1265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  intro k hk ⟨m, h⟩
  have h1 : 2 * k + 1 < m := by
    by_contra hc; push_neg at hc
    nlinarith [Nat.mul_le_mul hc hc]
  have h2 : m < 2 * k + 2 := by
    by_contra hc; push_neg at hc
    nlinarith [Nat.mul_le_mul hc hc]
  omega
