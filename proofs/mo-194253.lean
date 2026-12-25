import OMAStatements.S_mo_194253
import Mathlib

open OMA.S_mo_194253

theorem OMA.solution : type_of% @OMA.S_mo_194253.main := by
  constructor
  · intro g dG dZ δ n
    dsimp only
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · intro K L _ _ _ B hsym hinv ξ x y
    refine ⟨?_, ?_, ?_⟩
    · simp [kksForm]
    · unfold kksForm
      rw [← lie_skew x y, map_neg]
    · intro hcomm
      unfold kksForm
      calc B ξ ⁅x, y⁆ = B ⁅ξ, x⁆ y := (hinv ξ x y).symm
        _ = B (-⁅x, ξ⁆) y := by rw [← lie_skew ξ x]
        _ = B 0 y := by rw [hcomm, neg_zero]
        _ = 0 := by simp
