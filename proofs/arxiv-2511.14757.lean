import OMAStatements.S_arxiv_2511_14757

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y
  let E := EuclideanSpace ℝ (Fin d)
  let K : ℝ := (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)
  let a : ℝ := 2 * η * (1 - s)
  change η • gradient (fun z : E => Real.log (K * Real.exp (-(‖z - y‖ ^ 2) / a))) x =
    (1 - s)⁻¹ • (y - x)
  have ht : 0 < 1 - s := sub_pos.mpr hs
  have hK : 0 < K :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hη) ht) _
  have hlog :
      (fun z : E => Real.log (K * Real.exp (-(‖z - y‖ ^ 2) / a))) =
        fun z => Real.log K + (-a⁻¹) • ‖z - y‖ ^ 2 := by
    funext z
    rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hlog]
  have hcoef : (-a⁻¹) * 2 = -((η * (1 - s))⁻¹) := by
    dsimp [a]
    field_simp [hη.ne', ht.ne']
  have hgrad : HasGradientAt
      (fun z : E => Real.log K + (-a⁻¹) • ‖z - y‖ ^ 2)
      ((η * (1 - s))⁻¹ • (y - x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmap : InnerProductSpace.toDual ℝ E ((η * (1 - s))⁻¹ • (y - x)) =
        (-a⁻¹) • (2 • innerSL ℝ (x - y)) := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
        smul_apply, smul_eq_mul, two_smul, add_apply, innerSL_apply_apply, ← two_mul]
      rw [← neg_sub x y, inner_neg_left, ← mul_assoc, hcoef, neg_mul, mul_neg]
    rw [hmap]
    simpa only [id, ContinuousLinearMap.comp_id] using!
      (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.const_smul
        (-a⁻¹)).const_add (Real.log K)
  rw [hgrad.gradient, smul_smul]
  congr 1
  field_simp [hη.ne', ht.ne']
