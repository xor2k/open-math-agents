import OMAReductions.R_Erdos101_erdos_101_R60
import Mathlib

/-! The centroid, antimedial midpoints, signed areas, and distances along a median. -/

open EuclideanGeometry

private theorem lineMap_coord (P Q : ℝ²) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap P Q t i = (1 - t) * P i + t * Q i := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R60.H1
  intro _S _B _hB L₁ _hL₁ L₂ _hL₂ L₃ _hL₃ A B₀ C M₁ M₂ M₃ G A' B₀' C'
    hA hM₁ hB₀ hM₂ hC hM₃
  have hG₂ : G = AffineMap.lineMap B₀ M₂ (2 / 3 : ℝ) := by
    ext i
    simp only [G, M₁, M₂, lineMap_coord]
    ring
  have hG₃ : G = AffineMap.lineMap C M₃ (2 / 3 : ℝ) := by
    ext i
    simp only [G, M₁, M₃, lineMap_coord]
    ring
  refine ⟨AffineMap.lineMap_mem _ hA hM₁,
    hG₂ ▸ AffineMap.lineMap_mem _ hB₀ hM₂,
    hG₃ ▸ AffineMap.lineMap_mem _ hC hM₃,
    AffineMap.lineMap_mem _ hA hM₁,
    AffineMap.lineMap_mem _ hB₀ hM₂,
    AffineMap.lineMap_mem _ hC hM₃,
    hG₂, hG₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    simp only [G, A', lineMap_coord]
    ring
  · ext i
    simp only [B₀', C', M₂, M₃, lineMap_coord]
    ring
  · ext i
    simp only [C', A', M₃, M₁, lineMap_coord]
    ring
  · ext i
    simp only [A', B₀', M₁, M₂, lineMap_coord]
    ring
  · simp only [M₁, M₂, M₃, lineMap_coord]
    ring
  · simp only [A', B₀', C', M₁, M₂, M₃, lineMap_coord]
    ring
  · dsimp only [G, A']
    simp only [dist_left_lineMap, dist_lineMap_right, dist_right_lineMap]
    constructor <;> norm_num [Real.norm_eq_abs] <;> ring
