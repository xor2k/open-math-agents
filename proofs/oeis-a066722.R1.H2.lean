import OMAReductions.R_oeis_a066722_R1
import Mathlib

set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a066722_R1.H2 := by
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
