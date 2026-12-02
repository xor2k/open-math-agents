import OMAReductions.R_oeis_a067191_R1
import Mathlib

set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a067191_R1.H2 := by
  unfold OMA.R_oeis_a067191_R1.H2
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide
