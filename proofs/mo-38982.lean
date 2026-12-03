import OMAStatements.S_mo_38982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, not_or, not_and,
    not_lt]
  constructor
  · rintro ⟨⟨hax, hxc⟩, h1, h2⟩
    rcases lt_trichotomy x b with hxb | rfl | hbx
    · exact absurd (h1 hax) (not_le_of_gt hxb)
    · rfl
    · exact absurd hxc (not_lt_of_ge (h2 hbx))
  · rintro rfl
    refine ⟨⟨hab, hbc⟩, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
