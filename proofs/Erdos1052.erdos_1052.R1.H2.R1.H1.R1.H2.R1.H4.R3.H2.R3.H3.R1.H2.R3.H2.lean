import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3
import Mathlib

/-! If `2 ^ v ≤ n ≤ B` then `v ≤ Nat.log 2 B`, since `2 ^ v ≤ B`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3.H2 := by
  intro n B hn h2 hnB
  exact Nat.le_log_of_pow_le (by norm_num) (h2.trans hnB)
