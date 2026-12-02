import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1
import Mathlib

/-! The set of ordered pairs satisfying the three adjacency conditions is the
coercion to a set of the finset obtained by filtering all ordered pairs. -/

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1.H2 := by
  intro n F inst u v
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simp only [Finset.mem_univ, true_and]
