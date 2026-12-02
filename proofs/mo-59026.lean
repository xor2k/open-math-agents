import OMAStatements.S_mo_59026

open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_59026.main := by
  intro f c R hR hcont hdiff
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · exact circleIntegral.integral_radius_zero f c
  have hd : DifferentiableOn ℂ f (ball c R) :=
    fun z hz => (hdiff z hz).differentiableWithinAt
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  -- The integral of a primitive's derivative around a circle vanishes.
  -- adapted from `polynomial_rouche` in proofs/Erdos114.erdos_114.variants.large_n.R1.H2.lean
  have hzero : EqOn (circleIntegral f c) (fun _ => (0 : ℂ)) (Ico 0 R) := by
    intro r hr
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := F) hr.1 ?_
    intro z hz
    exact (hF z (mem_ball.mpr ((mem_sphere.mp hz).trans_lt hr.2))).hasDerivWithinAt
  -- Continuity in the radius extends the vanishing to the boundary circle.
  have hcontinuous : ContinuousOn (circleIntegral f c) (Icc 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun r : Icc (0 : ℝ) R => circleIntegral f c r)
    let p (x : Icc (0 : ℝ) R × ℝ) : ℂ := circleMap c x.1.1 x.2
    have hp : Continuous p :=
      Real.circleMap.continuous.comp (continuous_subtype_val.prodMap continuous_id)
    have hp_mem (x : Icc (0 : ℝ) R × ℝ) : p x ∈ closedBall c R :=
      mem_closedBall.mpr
        ((mem_sphere.mp (circleMap_mem_sphere c x.1.2.1 x.2)).trans_le x.1.2.2)
    have hf : Continuous (fun x => f (p x)) := hcont.comp_continuous hp hp_mem
    have hg : Continuous (fun x : Icc (0 : ℝ) R × ℝ =>
        (circleMap 0 x.1.1 x.2 * Complex.I) * f (p x)) :=
      (show Continuous (fun x : Icc (0 : ℝ) R × ℝ =>
        circleMap 0 x.1.1 x.2 * Complex.I) by fun_prop [circleMap]).mul hf
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 (2 * Real.pi)
  have hclosed : EqOn (circleIntegral f c) (fun _ => (0 : ℂ)) (Icc 0 R) :=
    hzero.of_subset_closure hcontinuous continuousOn_const Ico_subset_Icc_self
      (by rw [closure_Ico hRpos.ne])
  exact hclosed (right_mem_Icc.mpr hR)
