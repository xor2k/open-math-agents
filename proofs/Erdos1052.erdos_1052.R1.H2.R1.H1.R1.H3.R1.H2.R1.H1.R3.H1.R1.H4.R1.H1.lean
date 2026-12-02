import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1
import Mathlib

/-! The sum of the unitary divisors of a unitary perfect number is its Euler product. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R1.H1 := by
  intro n hn
  refine ⟨hn.2, ?_⟩
  simpa only [add_comm 1] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
