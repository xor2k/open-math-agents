import OMAReductions.R_Erdos101_erdos_101_R58
import Mathlib

/-! Coordinate expansion proves the squared-area identity, which gives the collinear syzygy
when the determinant vanishes. For ordered points on a line, distances are differences of
parameters times the distance between the endpoints. -/

open EuclideanGeometry

private theorem heron_identity (A B C : ℝ²) :
    let a₂ := (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2
    let b₂ := (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2
    let c₂ := (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2
    4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 =
      2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂) - (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2) := by
  dsimp only
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  refine ⟨heron_identity, ?_⟩
  intro S B hB L hL
  constructor
  · intro X Y Z hX hY hZ
    have hdet : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
      by_cases hXY : X = Y
      · simp [hXY]
      · have hline := OMA.R_Erdos101_erdos_101_R58.line_through (hB L hL) hX hY hXY
        rw [← hline] at hZ
        obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
        simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        ring
    have h := heron_identity X Y Z
    dsimp only at h ⊢
    rw [hdet, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · rintro p₀ p₁ p₂ p₃ r₁ r₂ _ _ hr₁ hr₁₂ hr₂ rfl rfl
    simp only [dist_left_lineMap, dist_lineMap_lineMap, dist_lineMap_right,
      Real.norm_eq_abs, Real.dist_eq, abs_of_nonneg hr₁, abs_of_nonneg (hr₁.trans hr₁₂),
      abs_of_nonneg (sub_nonneg.mpr hr₂), abs_of_nonneg (sub_nonneg.mpr (hr₁₂.trans hr₂)),
      abs_of_nonpos (sub_nonpos.mpr hr₁₂)]
    constructor <;> ring
