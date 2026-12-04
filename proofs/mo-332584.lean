import OMAStatements.S_mo_332584

open OMA.S_mo_332584
open scoped ContDiff Topology
open Filter Set

lemma determinant_square_mo332584 (x : ℝ) :
    (fderiv ℝ (fun y : ℝ => y ^ 2) x).toLinearMap.det = 2 * x := by
  have hx : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  rw [hx.hasFDerivAt.fderiv]
  have he : (ContinuousLinearMap.toSpanSingleton ℝ (2 * x)).toLinearMap =
      (2 * x) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    ext y
    simp [mul_comm]
  rw [he, LinearMap.det_smul]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_332584.main := by
  rintro ⟨h, hs, hh⟩
  have hp (x : ℝ) (hx : 0 < x) : h x = 2 * x := by
    simpa [determinant_square_mo332584, abs_of_pos (show 0 < 2 * x by positivity)] using
      hh x (by rw [determinant_square_mo332584]; positivity)
  have hn (x : ℝ) (hx : x < 0) : h x = -2 * x := by
    simpa [determinant_square_mo332584, abs_of_neg (show 2 * x < 0 by linarith), neg_mul] using
      hh x (by rw [determinant_square_mo332584]; linarith)
  have hzero : h 0 = 0 := by
    have hc : ContinuousAt h 0 := hs.continuous.continuousAt
    have hl : ContinuousAt (fun x : ℝ => 2 * x) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    have he : h =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] (fun x : ℝ => 2 * x) :=
      Filter.mem_of_superset self_mem_nhdsWithin fun x hx => hp x hx
    haveI : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := by
      exact?
    have hz := tendsto_nhds_unique hc.continuousWithinAt (hl.continuousWithinAt.congr' he.symm)
    exact hz.trans (mul_zero _)
  have hd : HasDerivAt h (deriv h 0) 0 :=
    (hs.differentiable (by simp) 0).hasDerivAt
  have hpos : HasDerivWithinAt h 2 (Set.Ici 0) 0 := by
    have hd' : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    apply hd'.hasDerivWithinAt.congr
    · intro x hx
      rcases eq_or_lt_of_le (show 0 ≤ x from hx) with hx | hx
      · simp [← hx, hzero]
      · exact hp x hx
    · simp [hzero]
  have hneg : HasDerivWithinAt h (-2) (Set.Iic 0) 0 := by
    have hd' : HasDerivAt (fun x : ℝ => -2 * x) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2)
    apply hd'.hasDerivWithinAt.congr
    · intro x hx
      rcases eq_or_lt_of_le (show x ≤ 0 from hx) with hx | hx
      · simp [hx, hzero]
      · exact hn x hx
    · simp [hzero]
  have hdp := hpos.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  have hdn := hneg.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
  have hp' := hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  have hn' := hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))
  linarith
