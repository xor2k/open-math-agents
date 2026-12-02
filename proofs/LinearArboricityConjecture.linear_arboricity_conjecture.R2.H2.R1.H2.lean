import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1.H2 := by
  intro V G v _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
