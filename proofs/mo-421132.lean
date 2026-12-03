import OMAStatements.S_mo_421132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  intro E _ _ p f
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq p f
  exact ⟨g, hg, hn⟩
