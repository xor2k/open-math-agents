import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.H2 := by
  intro S p hp
  classical
  rw [← Set.ncard_coe_finset (S.filter p)]
  congr 1
  ext a
  simp
