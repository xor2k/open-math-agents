import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Product formula for unitary perfect numbers

The unitary-divisor sum formula and its decomposition into proper divisors and the
number itself are from @adammcarter's reduction `Erdos1052.erdos_1052.R1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n
  by_cases hn : 0 < n
  · unfold Erdos1052.IsUnitaryPerfect
    rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne', two_mul,
      Nat.add_right_cancel_iff]
    exact and_comm
  · simp [Erdos1052.IsUnitaryPerfect, hn]
