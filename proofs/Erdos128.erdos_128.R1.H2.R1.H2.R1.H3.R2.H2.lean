import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2
import Mathlib

/-! A finite neighbor set and the adjacency filter on all vertices have the same cardinality. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro V _ _ G _ v
  -- adapted from `ncard_neighborSet_eq_card_filter` in Erdos128.erdos_128.R1.H2.R1.H2.R1.lean
  exact OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1.ncard_neighborSet_eq_card_filter G v
