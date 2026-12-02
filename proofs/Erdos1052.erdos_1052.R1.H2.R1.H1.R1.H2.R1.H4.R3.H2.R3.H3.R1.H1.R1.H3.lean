import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1
import Mathlib

/-! Every unitary perfect number is at least six. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1.H3 := by
  intro n hn
  by_contra h
  have hn_lt : n < 6 := by omega
  interval_cases n <;>
    (revert hn
     unfold Erdos1052.IsUnitaryPerfect Erdos1052.properUnitaryDivisors
     decide)
