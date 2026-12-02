import OMAReductions.R_oeis_a051451_R1
import Mathlib

-- adapted from `finite_part` in reductions/oeis-a051451.R1.lean
theorem OMA.solution : OMA.R_oeis_a051451_R1.H1 := by
  exact OMA.R_oeis_a051451_R1.finite_part
