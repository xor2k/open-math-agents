import OMAReductions.R_Erdos101_erdos_101_R55
import Mathlib

/-! Euler's quadrilateral identity and Varignon's area law follow by expanding midpoint
coordinates. The vanishing correction term in Euler's identity forces the diagonal midpoints
to coincide. -/

open EuclideanGeometry

private theorem midpoint_coord (P Q : ℝ²) (i : Fin 2) :
    (AffineMap.lineMap P Q (1 / 2 : ℝ)) i = (P i + Q i) / 2 := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R55.H1
  intro S B _ L₁ _ L₂ _ A B₀ C D hA hC hB₀ hD G₁ G₂ M₁ M₂ M₃ M₄
  have hG₁ : G₁ ∈ L₁ := AffineMap.lineMap_mem (1 / 2 : ℝ) hA hC
  have hG₂ : G₂ ∈ L₂ := AffineMap.lineMap_mem (1 / 2 : ℝ) hB₀ hD
  have hEuler :
      ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) +
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) +
        ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) +
        ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) =
        ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) +
          ((B₀ 0 - D 0) ^ 2 + (B₀ 1 - D 1) ^ 2) +
          4 * ((G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2) := by
    simp only [G₁, G₂, midpoint_coord]
    ring
  refine ⟨hG₁, hG₂, ?_, ?_, ?_, hEuler, ?_⟩
  · apply PiLp.ext
    intro i
    simp only [M₁, M₃, G₁, G₂, midpoint_coord]
    ring
  · apply PiLp.ext
    intro i
    simp only [M₂, M₄, G₁, G₂, midpoint_coord]
    ring
  · simp only [M₁, M₂, M₄, midpoint_coord]
    ring
  · intro hSides
    have hSquares : (G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2 = 0 := by
      rw [hSides] at hEuler
      linarith only [hEuler]
    have hZeros := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hSquares
    have hG : G₁ = G₂ := by
      apply PiLp.ext
      rw [Fin.forall_fin_two]
      simpa only [sq_eq_zero_iff, sub_eq_zero] using hZeros
    exact ⟨hG, hG₁, hG ▸ hG₂⟩
