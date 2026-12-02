import OMAReductions.R_mo_480766_R1
import Mathlib

/-! Direct evaluation: (-1)^4 + (-1)^3 + (-1)^2 + 1 = 2 and 0^4 + (-1)^3 + 0^2 + 1 = 0. -/

theorem OMA.solution : OMA.R_mo_480766_R1.H1 := by
  unfold OMA.R_mo_480766_R1.H1
  norm_num
