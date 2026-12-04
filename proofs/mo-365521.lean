import OMAStatements.S_mo_365521

open OMA.S_mo_365521
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_365521.main := by
  intro n a b c h
  let u := c - a
  let v := b - c
  have huv_add : u + v = b - a := by
    dsimp [u, v]
    abel
  have hmid : c - midpoint ℝ a b = (1 / 2 : ℝ) • (u - v) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    dsimp [u, v]
    module
  have hnorm : ‖u - v‖ < ‖u + v‖ := by
    rw [dist_eq_norm, dist_comm a b, dist_eq_norm, hmid, ← huv_add, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  have hsq : ‖u - v‖ ^ 2 < ‖u + v‖ ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  have huv : 0 < ⟪u, v⟫ := by
    rw [norm_add_sq_real, norm_sub_sq_real] at hsq
    linarith
  have hformula (t : ℝ) : dist b (AffineMap.lineMap c a t) ^ 2 =
      ‖v‖ ^ 2 + 2 * t * ⟪u, v⟫ + t ^ 2 * ‖u‖ ^ 2 := by
    have hline : b - AffineMap.lineMap c a t = t • u + v := by
      rw [AffineMap.lineMap_apply_module]
      dsimp [u, v]
      module
    rw [dist_eq_norm, hline, norm_add_sq_real, real_inner_smul_left, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  intro s hs t ht hst
  have ht2 : s ^ 2 ≤ t ^ 2 := (sq_le_sq₀ hs.1 ht.1).2 hst.le
  have hlin := mul_pos (sub_pos.mpr hst) huv
  have hquad := mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg ‖u‖)
  have hdist : dist b (AffineMap.lineMap c a s) ^ 2 <
      dist b (AffineMap.lineMap c a t) ^ 2 := by
    rw [hformula, hformula]
    nlinarith only [hlin, hquad]
  exact (sq_lt_sq₀ dist_nonneg dist_nonneg).1 hdist
