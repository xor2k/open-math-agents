import OMAStatements.S_arxiv_2401_05229
import Mathlib

open OMA.S_arxiv_2401_05229

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ ⟨j, hj⟩
  set G := OAb π O
  have hne : ∃ n, 1 ≤ n ∧ (⊤ : Subgroup G).lowerCentralSeries n = ⊥ := by
    refine ⟨j + 1, by omega, ?_⟩
    rw [eq_bot_iff, ← hj]
    exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ j)
  have hn := Nat.sInf_mem (s := {j : ℕ | 1 ≤ j ∧ (⊤ : Subgroup G).lowerCentralSeries j = ⊥}) hne
  have hn1 : 1 ≤ nilClass G := hn.1
  have hn2 : (⊤ : Subgroup G).lowerCentralSeries (nilClass G) = ⊥ := hn.2
  constructor
  · apply Nat.sInf_le
    refine ⟨by omega, ?_⟩
    have h1 : (⊤ : Subgroup π).lowerCentralSeries (nilClass G) ≤ O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1 := by
      have hk : (⊤ : Subgroup π).lowerCentralSeries (nilClass G) ≤
          (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)).ker := by
        rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
        exact hn2
      rwa [QuotientGroup.ker_mk'] at hk
    calc O ⊓ (⊤ : Subgroup π).lowerCentralSeries (nilClass G + 1)
        ≤ (⊤ : Subgroup π).lowerCentralSeries (nilClass G + 1) := inf_le_right
      _ = ⁅(⊤ : Subgroup π).lowerCentralSeries (nilClass G), ⊤⁆ := rfl
      _ ≤ ⁅O, ⊤⁆ := Subgroup.commutator_mono (h1.trans inf_le_left) le_rfl
  · apply Nat.sInf_le
    refine ⟨hn1, ?_⟩
    rw [eq_bot_iff, ← hn2]
    exact Subgroup.derived_le_lower_central _
