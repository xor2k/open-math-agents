import OMAStatements.S_mo_497414

open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem triangle_distance_identity (x y z : E) :
    ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 + ‖x + y + z‖ ^ 2 =
      3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left]
  ring

-- adapted from `hsum_eq` in Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H1.lean
private theorem centered_distance_sum (x y z : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h : x + y + z = 0) :
    ‖x - y‖ ^ 2 + ‖x - z‖ ^ 2 = 6 := by
  have hinner : ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ = 0 := by
    rw [← inner_add_right, ← inner_add_right, h, inner_zero_right]
  rw [real_inner_self_eq_norm_sq, hx] at hinner
  rw [norm_sub_sq_real, norm_sub_sq_real, hx, hy, hz]
  linarith

end

-- The supporting line for the reciprocal square root at squared distance three.
-- adapted from `inv_ge_tangent` in wp-thomson-problem.lean
private theorem reciprocal_bound {x : ℝ} (hx : 0 < x) :
    9 ≤ 6 * Real.sqrt 3 * (1 / x) + x ^ 2 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [← sub_nonneg]
  have hfactor : 6 * Real.sqrt 3 * (1 / x) + x ^ 2 - 9 =
      (x - Real.sqrt 3) ^ 2 * (x + 2 * Real.sqrt 3) / x := by
    field_simp
    linear_combination (3 * x - 2 * Real.sqrt 3) * hsq
  rw [hfactor]
  positivity

theorem OMA.solution : type_of% @OMA.S_mo_497414.main := by
  intro n p₁ p₂ p₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hdist : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 +
      ‖p₁ + p₂ + p₃‖ ^ 2 = 9 := by
    rw [triangle_distance_identity, h₁, h₂, h₃]
    norm_num
  set s := Real.sqrt 3
  set potential := 1 / ‖p₁ - p₂‖ + 1 / ‖p₁ - p₃‖ + 1 / ‖p₂ - p₃‖
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hscale : 6 * s * s = 18 := by nlinarith only [hsq]
  have hbound : 18 + ‖p₁ + p₂ + p₃‖ ^ 2 ≤ 6 * s * potential := by
    have hpair (u v : EuclideanSpace ℝ (Fin (n + 1))) (hne : u ≠ v) :
        9 ≤ 6 * s * (1 / ‖u - v‖) + ‖u - v‖ ^ 2 :=
      reciprocal_bound (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    dsimp [potential]
    linarith only [hdist, hpair p₁ p₂ h₁₂, hpair p₁ p₃ h₁₃, hpair p₂ p₃ h₂₃]
  constructor
  · apply (mul_le_mul_iff_of_pos_left (show 0 < 6 * s by positivity)).mp
    linarith only [hscale, hbound, sq_nonneg ‖p₁ + p₂ + p₃‖]
  constructor
  · intro heq
    rw [heq, hscale] at hbound
    apply norm_eq_zero.mp
    nlinarith only [hbound, norm_nonneg (p₁ + p₂ + p₃)]
  · intro hcenter
    have hsum₁ := centered_distance_sum p₁ p₂ p₃ h₁ h₂ h₃ hcenter
    have hsum₂ := centered_distance_sum p₂ p₁ p₃ h₂ h₁ h₃ (by
      rw [add_comm p₂ p₁, hcenter])
    rw [norm_sub_rev p₂ p₁] at hsum₂
    have htotal : ‖p₁ - p₂‖ ^ 2 + ‖p₁ - p₃‖ ^ 2 + ‖p₂ - p₃‖ ^ 2 = 9 := by
      simpa [hcenter] using hdist
    have hd₁₂ : ‖p₁ - p₂‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp (by
      linarith only [htotal, hsum₁, hsum₂, hsq])
    have hd₁₃ : ‖p₁ - p₃‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp (by
      linarith only [htotal, hsum₁, hsum₂, hsq])
    have hd₂₃ : ‖p₂ - p₃‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp (by
      linarith only [htotal, hsum₁, hsum₂, hsq])
    dsimp [potential]
    rw [hd₁₂, hd₁₃, hd₂₃]
    field_simp
    nlinarith only [hsq]
