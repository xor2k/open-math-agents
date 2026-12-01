import OMAStatements.S_mo_353425

open scoped InnerProductSpace

/-- Orthogonal projection from the larger subspace to the smaller one has a
nonzero kernel, and a unit vector in that kernel is at distance `√2` from
each unit vector in the smaller subspace. -/
private lemma hausdorffEDist_unit_spheres_of_finrank_lt {n : ℕ}
    (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (h : Module.finrank ℝ Y < Module.finrank ℝ X) :
    ENNReal.ofReal (Real.sqrt 2) ≤ Metric.hausdorffEDist
      ((X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1)
      ((Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
  let p : X →ₗ[ℝ] Y := Y.orthogonalProjectionOnto.toLinearMap.comp X.subtype
  -- The rank-nullity argument for a nonzero kernel follows Paul Roulleau (mo-437602.lean).
  have hker : LinearMap.ker p ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have huY : (u : EuclideanSpace ℝ (Fin n)) ∈ Yᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hu)
  let x : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))
  have hx : ‖x‖ = 1 := by
    change ‖‖u‖⁻¹ • (u : EuclideanSpace ℝ (Fin n))‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)
  have hxX : x ∈ (X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1 :=
    ⟨X.smul_mem _ u.property, mem_sphere_zero_iff_norm.mpr hx⟩
  have hxY : x ∈ Yᗮ := Yᗮ.smul_mem _ huY
  refine le_trans (Metric.le_infEDist.mpr ?_) (Metric.infEDist_le_hausdorffEDist_of_mem hxX)
  intro y hy
  have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy.2
  have hxy : ⟪x, y⟫_ℝ = 0 := Y.inner_left_of_mem_orthogonal hy.1 hxY
  have hsq : ‖x - y‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hxy, hx, hy_norm]
    norm_num
  have hdist : dist x y = Real.sqrt 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y)), hsq]
  rw [edist_dist, hdist]

theorem OMA.solution : type_of% @OMA.S_mo_353425.main := by
  intro n X Y h
  have hs : (1 : ENNReal) < ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
    simpa only [Real.sqrt_one] using
      (Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
  rcases lt_or_gt_of_ne h with hXY | hYX
  · rw [Metric.hausdorffEDist_comm]
    exact hs.trans_le (hausdorffEDist_unit_spheres_of_finrank_lt Y X hXY)
  · exact hs.trans_le (hausdorffEDist_unit_spheres_of_finrank_lt X Y hYX)
