import OMAStatements.S_arxiv_2506_09840

open scoped InnerProductSpace
open OMA.S_arxiv_2506_09840

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09840.main := by
  intro n e he θ hθ₀ hθπ r hr
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun _ => ?_
  let s := Real.sin θ
  let c := Real.cos θ
  let a := ⟪e, x⟫_ℝ
  let t := c / s * a
  let y := x - (r * c) • e
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hst : s * t = c * a := by
    dsimp [t]
    field_simp
  have hy_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (r * c) * a + (r * c) ^ 2 := by
    dsimp [y]
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e x, norm_smul, he,
      mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [a]
    ring
  have hrad : 0 ≤ ‖x‖ ^ 2 + t ^ 2 := by positivity
  have hdiff : ‖x‖ ^ 2 + t ^ 2 - (r * s + t) ^ 2 = ‖y‖ ^ 2 - r ^ 2 := by
    linear_combination -hy_sq - 2 * r * hst - r ^ 2 * hsc
  change (Real.sqrt (‖x‖ ^ 2 + (c / s) ^ 2 * a ^ 2) - t) / s = r ↔ ‖y‖ = r
  rw [← mul_pow, show c / s * a = t from rfl, div_eq_iff (ne_of_gt hs), sub_eq_iff_eq_add]
  constructor
  · intro h
    have hsq := Real.sq_sqrt hrad
    rw [h] at hsq
    apply (sq_eq_sq₀ (norm_nonneg y) hr.le).mp
    linarith only [hdiff, hsq]
  · intro hy
    have hb : |⟪e, y⟫_ℝ| ≤ r := by
      simpa only [he, hy, one_mul] using abs_real_inner_le_norm e y
    have hbound : |c * ⟪e, y⟫_ℝ| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans hb
    have hprod : -r ≤ c * ⟪e, y⟫_ℝ := (abs_le.mp hbound).1
    have hinner : ⟪e, y⟫_ℝ = a - r * c := by
      simp only [y, a, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one]
    have hsign : 0 ≤ r * s + t := by
      apply nonneg_of_mul_nonneg_right ?_ hs
      calc
        s * (r * s + t) = r + c * ⟪e, y⟫_ℝ := by
          linear_combination hst - c * hinner + r * hsc
        _ ≥ 0 := by linarith only [hprod]
    apply (Real.sqrt_eq_iff_eq_sq hrad hsign).2
    rw [hy] at hdiff
    linarith only [hdiff]
