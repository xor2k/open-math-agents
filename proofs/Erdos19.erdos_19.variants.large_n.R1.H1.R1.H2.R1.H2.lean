import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1
import Mathlib

/-! The two hypotheses on the existence of a proper colouring of the full family contradict
each other for every ground-set size. -/

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1.H2
  intro R
  refine Filter.Eventually.of_forall ?_
  intro n K L _ _ _ _ hbad _ _ _ _ _ hcolour
  exact hbad hcolour
