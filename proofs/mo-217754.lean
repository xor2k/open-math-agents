import OMAStatements.S_mo_217754
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  have h := Finset.card_le_card_shatterer F
  have h2 := Finset.card_shatterer_le_sum_vcDim (𝒜 := F)
  simp at h2 ⊢
  omega
