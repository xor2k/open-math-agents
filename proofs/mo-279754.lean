import OMAStatements.S_mo_279754
import Mathlib

open OMA.S_mo_279754 in
theorem OMA.solution : type_of% @OMA.S_mo_279754.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h2, h6⟩ := hn
  interval_cases n <;>
  refine ⟨?_, ?_⟩ <;>
  simp only [Matrix.permanent] <;>
  decide +kernel
