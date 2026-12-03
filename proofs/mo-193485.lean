import OMAStatements.S_mo_193485
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨fun c r hr ⟨h1, h2⟩ => ?_, fun r hr => ⟨0, 1, by simpa using hr, by simpa using hr⟩⟩
  rw [abs_lt] at h1 h2
  have h1 := h1; have h2 := h2
  linarith [h1.1, h1.2, h2.1, h2.2]
