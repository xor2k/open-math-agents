import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3
import Mathlib

/-! An upper bound for the 2-adic valuation from the natural logarithm. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H3_R3.H2 := by
  intro n B _ hpow hnB
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (hpow.trans hnB)
