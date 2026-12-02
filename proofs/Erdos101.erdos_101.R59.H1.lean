import OMAReductions.R_Erdos101_erdos_101_R59
import Mathlib

/-!
# Thales's identity and the six midpoint distances

The three cyclic dot products sum to zero. Differences of opposite-edge squared sums
and of squared distances from the centroid are scalar multiples of these dot products.
-/

open EuclideanGeometry

private lemma midpoint_apply (P Q : ℝ²) (i : Fin 2) :
    AffineMap.lineMap P Q (1 / 2 : ℝ) i = (P i + Q i) / 2 := by
  rw [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  simp only [smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R59.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R59.H1
  constructor
  · intro A B₀ X
    dsimp only
    simp only [midpoint_apply]
    ring
  · intro _ _ _ L₁ _ L₂ _ L₃ _ M₁ _ M₂ _ M₃ _ A B₀ C H
      hB₀L₁ hCL₁ hCL₂ hAL₂ hAL₃ hB₀L₃ hAM₁ hHM₁ hB₀M₂ hHM₂ hCM₃ hHM₃ h₁ h₂
    dsimp only
    have h₃ : (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 := by
      linear_combination -h₁ - h₂
    refine ⟨AffineMap.lineMap_mem _ hB₀L₁ hCL₁, AffineMap.lineMap_mem _ hCL₂ hAL₂,
      AffineMap.lineMap_mem _ hAL₃ hB₀L₃, AffineMap.lineMap_mem _ hAM₁ hHM₁,
      AffineMap.lineMap_mem _ hB₀M₂ hHM₂, AffineMap.lineMap_mem _ hCM₃ hHM₃,
      h₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination 2 * h₂
    · linear_combination 2 * h₃
    all_goals simp only [midpoint_apply]
    · linear_combination (1 / 4 : ℝ) * h₂
    · linear_combination (-1 / 4 : ℝ) * h₁
    · linear_combination (1 / 4 : ℝ) * h₂
    · linear_combination (-1 / 4 : ℝ) * h₁
    · ring
