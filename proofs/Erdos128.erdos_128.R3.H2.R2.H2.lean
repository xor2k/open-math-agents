import OMAReductions.R_Erdos128_erdos_128_R3_H2_R2
import Mathlib

/-! The handshaking identity on an induced subgraph counts each edge twice. -/

-- adapted from `two_mul_induce_edgeSet_ncard` in Erdos128.erdos_128.R3.lean
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R2.H2 := by
  intro V _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R3.two_mul_induce_edgeSet_ncard G S
