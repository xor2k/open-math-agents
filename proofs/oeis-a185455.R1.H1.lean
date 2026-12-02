import OMAReductions.R_oeis_a185455_R1
import Mathlib

-- Credit: finite orbit verification as in @conormcfarland's Collatz residue proof.
theorem OMA.solution : OMA.R_oeis_a185455_R1.H1 := by
  intro M hM
  refine ⟨160, lt_of_le_of_lt hM ?_⟩
  have hOrbit : OMA.S_oeis_a185455.f^[160] 7 = 1329318938708 := by decide +kernel
  rw [hOrbit]
  decide
