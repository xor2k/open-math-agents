import OMAStatements.S_mo_5126

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_5126.main := by
  constructor
  · intro R _ V W _ _ _ _ A RA B RB w hA hB
    apply TensorProduct.ext'
    intro x y
    have hx := LinearMap.congr_fun hA x
    have hy := LinearMap.congr_fun hB y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at hx hy
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply]
    rw [sub_eq_iff_eq_add.mp hx, eq_sub_of_add_eq hy, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul, add_assoc,
      add_sub_cancel]
  · intro a b c R ha hb
    have ha' : a ∈ Metric.ball c R := by rwa [Metric.mem_ball, dist_eq_norm]
    have hf : DifferentiableOn ℂ (fun z : ℂ => (z + b)⁻¹) (Metric.closedBall c R) := by
      intro z hz
      have hn : z + b ≠ 0 := by
        intro h
        rw [Metric.mem_closedBall, dist_eq_norm, eq_neg_of_add_eq_zero_left h] at hz
        exact hb.not_ge hz
      exact ((differentiableAt_id.add_const b).inv hn).differentiableWithinAt
    simpa only [smul_eq_mul] using
      (hf.diffContOnCl_ball (Set.Subset.refl _)).two_pi_i_inv_smul_circleIntegral_sub_inv_smul ha'
