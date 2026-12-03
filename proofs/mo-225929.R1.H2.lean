import OMAReductions.R_mo_225929_R1
import Mathlib

-- The reduction's fourth-power argument excludes integral limiting powers.
theorem OMA.solution : OMA.R_mo_225929_R1.H2 := by
  exact OMA.R_mo_225929_R1.prime_prefix_limit
