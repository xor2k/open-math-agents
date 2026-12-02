import OMAStatements.S_arxiv_2302_14043
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨fun E _ _ g ω γ x xh h => ⟨fun k xs => ?_, fun k => ?_⟩, fun L μ δ ω hL hμL hδ hω hωL => ⟨?_, ?_⟩⟩
  · have hx := (h k).1
    have h1 : x (k + 1) - xs = (x (k + 1) - x k) + (x k - xs) := by abel
    have h2 : x (k + 1) - xh k = (x (k + 1) - x k) + (x k - xh k) := by abel
    rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
    have hsub : x (k + 1) - x k = -(ω • g k (xh k)) := by rw [hx]; abel
    have hnorm : ‖xh k - x k‖ = ‖x k - xh k‖ := norm_sub_rev (xh k) (x k)
    rw [hnorm]
    have hinner : ⟪x (k + 1) - x k, x k - xs⟫ = ⟪x (k + 1) - x k, x k - xh k⟫ - ω * ⟪g k (xh k), xh k - xs⟫ := by
      rw [hsub, inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left]
      have h3 : x k - xs = (x k - xh k) + (xh k - xs) := by abel
      rw [h3, inner_add_right]
      ring
    linarith
  · have hk := h k
    have hk1 := h (k + 1)
    rw [hk1.2, hk1.1, hk.2]
    rw [smul_sub]
    abel
  · have hωL' : 4 * ω * L ≤ 1 := by
      have h4L : (0 : ℝ) < 4 * L := by positivity
      calc 4 * ω * L = ω * (4 * L) := by ring
        _ ≤ (1 / (4 * L)) * (4 * L) := by gcongr
        _ = 1 := by field_simp
    have h1 : ω * μ ≤ ω * L := by gcongr
    have h2 : 0 ≤ ω ^ 2 * δ := by positivity
    nlinarith [sq_nonneg (4 * ω * L - 1), mul_nonneg hω hL.le]
  · have hωL' : 4 * ω * L ≤ 1 := by
      have h4L : (0 : ℝ) < 4 * L := by positivity
      calc 4 * ω * L = ω * (4 * L) := by ring
        _ ≤ (1 / (4 * L)) * (4 * L) := by gcongr
        _ = 1 := by field_simp
    have h1 : ω * μ ≤ ω * L := by gcongr
    have h2 : 0 ≤ ω ^ 2 * δ := by positivity
    nlinarith [sq_nonneg (4 * ω * L - 1), mul_nonneg hω hL.le]
