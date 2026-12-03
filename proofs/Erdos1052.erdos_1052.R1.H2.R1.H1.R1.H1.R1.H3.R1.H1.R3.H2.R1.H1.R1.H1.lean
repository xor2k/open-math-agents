import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1
import Mathlib

/-!
# The unitary-divisor criterion for perfectness

The unitary-divisor sum identities are from the reduction by @adammcarter.
-/

open OMA.R_Erdos1052_erdos_1052_R1
  (prod_eq_two_mul sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro n
  constructor
  · intro hn
    exact ⟨hn.2, prod_eq_two_mul hn⟩
  · rintro ⟨hn, hprod⟩
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne', two_mul] at hprod
    exact Nat.add_right_cancel hprod
