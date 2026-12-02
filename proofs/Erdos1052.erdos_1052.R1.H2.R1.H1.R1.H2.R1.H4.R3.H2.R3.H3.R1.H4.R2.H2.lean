import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2
import Mathlib

/-! If `2^a + 1 ≤ B` then `a ≤ Nat.log 2 B`. -/

/-- If `2^a + 1 ≤ B` then `2^a ≤ B`, hence `a ≤ log₂ B`. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2.H2 := by
  intro a B h
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)
