import OMAReductions.R_oeis_a400984_R1
import Mathlib

set_option maxRecDepth 40000 in
lemma OMA.h2aux : OMA.R_oeis_a400984_R1.H2 := OMA.R_oeis_a400984_R1.h2_true

theorem OMA.solution : OMA.R_oeis_a400984_R1.H2 := by
  exact OMA.h2aux
