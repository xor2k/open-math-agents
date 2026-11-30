import OMAStatements.S_mo_253990
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253990.main) := by
  rintro ⟨C, hC, h⟩
  have h1 := h (C + 1)
  simp only [OMA.S_mo_253990.rhoPsi, OMA.S_mo_253990.L, OMA.S_mo_253990.rhoPhi] at h1
  rw [abs_of_pos (by linarith)] at h1
  nlinarith
