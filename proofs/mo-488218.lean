import OMAStatements.S_mo_488218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488218.main := by
  intro K _ A _
  obtain ⟨V, hV⟩ := (LocalSubring.mk A).exists_le_valuationSubring
  exact ⟨V, hV.1, hV.2⟩
