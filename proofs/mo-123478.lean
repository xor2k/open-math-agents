import OMAStatements.S_mo_123478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123478.main := by
  intro E _ _ s
  have h := s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  exact ⟨h, h.isClosed⟩
