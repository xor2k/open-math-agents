import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2
import Mathlib

/-! Subtracting `t * h3 = s1 * h2` from `h3 = (1 - s1) * h1 + s1 * h2` gives
`(1 - t) * h3 = (1 - s1) * h1`. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R3_H3_R2.H3
  intro h1 h2 h3 s1 t hA hB
  linear_combination hA - hB
