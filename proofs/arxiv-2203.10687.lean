import OMAStatements.S_arxiv_2203_10687

open InnerProductGeometry Metric NormedSpace OMA.S_arxiv_2203_10687

private theorem dist_normalize_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {x y : E} (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    dist (normalize x) (normalize y) ≤ (2 / r) * dist x y := by
  have hy_unit : ‖normalize y‖ = 1 := norm_normalize (norm_pos_iff.mp (hr.trans_le hy))
  have hdecomp :
      ‖x‖ • (normalize x - normalize y) = (x - y) + (‖y‖ - ‖x‖) • normalize y := by
    rw [smul_sub, norm_smul_normalize, sub_smul, norm_smul_normalize]
    abel
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div]
  apply (le_div_iff₀ hr).2
  calc
    ‖normalize x - normalize y‖ * r ≤ ‖x‖ * ‖normalize x - normalize y‖ := by
      rw [mul_comm _ r]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ‖‖x‖ • (normalize x - normalize y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • normalize y‖ := by rw [hdecomp]
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • normalize y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, hy_unit, mul_one, abs_sub_comm]
      exact add_le_add_right (abs_norm_sub_norm_le x y) _
    _ = 2 * ‖x - y‖ := (two_mul _).symm

private theorem uniformContinuousOn_angle (m : ℕ) {r : ℝ} (hr : 0 < r) :
    UniformContinuousOn (fun p => angle p.1 p.2) (angleDomain m r) := by
  let E := EuclideanSpace ℝ (Fin m)
  let normalizePair (p : E × E) := (normalize p.1, normalize p.2)
  let S := sphere (0 : E) 1
  have hnorm : UniformContinuousOn normalizePair (angleDomain m r) := by
    apply LipschitzOnWith.uniformContinuousOn (K := ⟨2 / r, by positivity⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    change dist (normalizePair p) (normalizePair q) ≤ (2 / r) * dist p q
    rw [Prod.dist_eq, Prod.dist_eq, mul_max_of_nonneg _ _ (by positivity)]
    exact max_le_max (dist_normalize_le hr hp.1 hq.1) (dist_normalize_le hr hp.2 hq.2)
  have hmem {x : E} (hx : r ≤ ‖x‖) : normalize x ∈ S := by
    have hne := norm_pos_iff.mp (hr.trans_le hx)
    simpa [S, mem_sphere, dist_zero_right] using norm_normalize hne
  have hmaps : Set.MapsTo normalizePair (angleDomain m r) (S ×ˢ S) :=
    fun _ hp => ⟨hmem hp.1, hmem hp.2⟩
  have hS : IsCompact S := isCompact_sphere _ _
  have hangle : UniformContinuousOn (fun p : E × E => angle p.1 p.2) (S ×ˢ S) := by
    refine (hS.prod hS).uniformContinuousOn_of_continuous ?_
    intro p hp
    have hne {x : E} (hx : x ∈ S) : x ≠ 0 := by
      intro hx0
      simp [S, hx0] at hx
    exact (continuousAt_angle (hne hp.1) (hne hp.2)).continuousWithinAt
  exact (hangle.comp hnorm hmaps).congr (by
    intro p _
    simp [normalizePair])

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10687.main := by
  intro m _ r hr
  have hangle := uniformContinuousOn_angle m hr
  exact ⟨Real.lipschitzWith_cos.uniformContinuous.comp_uniformContinuousOn hangle,
    Real.lipschitzWith_sin.uniformContinuous.comp_uniformContinuousOn hangle⟩
