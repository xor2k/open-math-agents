import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R2
import Mathlib

/-! Cardinality of a union of three pairwise disjoint finite sets: the union of the first two is
disjoint from the third, so cardinalities add twice. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  classical
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
