import OMAReductions.R_Erdos101_erdos_101_R61
import Mathlib

/-! Coordinate proofs of the Torricelli–Weitzenböck formula and Napoleon's theorem. -/

open EuclideanGeometry

private noncomputable def triangleCentroid (P Q R : ℝ²) : ℝ² :=
  AffineMap.lineMap P (AffineMap.lineMap Q R (1 / 2 : ℝ)) (2 / 3 : ℝ)

private theorem triangleCentroid_apply (P Q R : ℝ²) (i : Fin 2) :
    triangleCentroid P Q R i = (P i + Q i + R i) / 3 := by
  simp only [triangleCentroid, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

private theorem eq_half {x y : ℝ} (h : 2 * x = y) : x = y / 2 := by
  linarith only [h]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R61.H1 := by
  intro _ _ _ A B C P₁ P₂ P₃ s hs hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₃₀ hp₃₁ N₁ N₂ N₃
  have hN₁ (i : Fin 2) : N₁ i = (P₁ i + B i + C i) / 3 :=
    triangleCentroid_apply P₁ B C i
  have hN₂ (i : Fin 2) : N₂ i = (P₂ i + C i + A i) / 3 :=
    triangleCentroid_apply P₂ C A i
  have hN₃ (i : Fin 2) : N₃ i = (P₃ i + A i + B i) / 3 :=
    triangleCentroid_apply P₃ A B i
  have hcentroid : triangleCentroid N₁ N₂ N₃ = triangleCentroid A B C := by
    apply PiLp.ext
    intro i
    have hsum : P₁ i + P₂ i + P₃ i = A i + B i + C i := by
      fin_cases i
      · change P₁ 0 + P₂ 0 + P₃ 0 = A 0 + B 0 + C 0
        linear_combination (hp₁₀ + hp₂₀ + hp₃₀) / 2
      · change P₁ 1 + P₂ 1 + P₃ 1 = A 1 + B 1 + C 1
        linear_combination (hp₁₁ + hp₂₁ + hp₃₁) / 2
    simp only [triangleCentroid_apply, hN₁, hN₂, hN₃]
    linear_combination hsum / 9
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hcentroid⟩
  -- Expanding the squared distances leaves polynomials in the vertex coordinates and s.
  all_goals
    simp only [hN₁, hN₂, hN₃, eq_half hp₁₀, eq_half hp₁₁, eq_half hp₂₀, eq_half hp₂₁,
      eq_half hp₃₀, eq_half hp₃₁]
    ring_nf
    simp only [hs]
    ring
