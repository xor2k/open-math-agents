import OMAStatements.S_mo_61604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_61604.main := by
  intro A B C A' B' _ _ _ _ _ i p j d e hex hj hc b z hz
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨b - i a, ?_, ?_⟩
    · rw [map_sub, (hex (i a)).2 ⟨a, rfl⟩, sub_zero]
    · rw [map_sub, hc, hz, sub_self]
  · rintro ⟨b₀, h1, h2⟩
    obtain ⟨a, ha⟩ := (hex (b - b₀)).1 (by rw [map_sub, h1, sub_self])
    refine ⟨a, hj ?_⟩
    rw [← hc, ha, map_sub, h2, sub_zero, hz]
