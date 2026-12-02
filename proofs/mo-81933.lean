import OMAStatements.S_mo_81933

open OMA.S_mo_81933

/-- The unit spike at an interior point cannot be uniformly approximated by
functions continuous at that point. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  classical
  intro h
  obtain ⟨U, _, _, _, hDense, hRates⟩ := h 1 zero_lt_one
  have hzero : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> norm_num
  let z : Interval := ⟨0, Set.Ioo_subset_Icc_self hzero⟩
  let spike : BoundedFuncs := lp.single ⊤ z 1
  obtain ⟨p, hpBall, hpUnion⟩ := Metric.dense_iff.mp hDense spike (1 / 4) (by norm_num)
  obtain ⟨n, hp⟩ := Set.mem_iUnion.mp hpUnion
  have hpNorm : ‖p - spike‖ < 1 / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hpBall
  have hpoint (i : Interval) : |p i - spike i| < 1 / 4 := by
    have hle := lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (p - spike) i
    exact lt_of_le_of_lt (by simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using hle)
      hpNorm
  have hz : extension p 0 = p z := dif_pos (Set.Ioo_subset_Icc_self hzero)
  have hspike : spike z = 1 := lp.single_apply_self ⊤ z 1
  have hval := (abs_lt.mp (hpoint z)).1
  rw [hspike, ← hz] at hval
  have hcont := (hRates.1 n p hp).continuousOn 0 hzero
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 4) (by norm_num)
  let x : ℝ := min (δ / 2) (1 / 2)
  have hxpos : 0 < x := lt_min (by positivity) (by norm_num)
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hxδ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
    exact (min_le_left _ _).trans_lt (by linarith)
  let i : Interval := ⟨x, Set.Ioo_subset_Icc_self hx⟩
  have hi : i ≠ z := fun heq => hxpos.ne' (congrArg Subtype.val heq)
  have hix : extension p x = p i := dif_pos (Set.Ioo_subset_Icc_self hx)
  have hspike' : spike i = 0 := lp.single_apply_ne ⊤ z 1 hi
  have hv := (abs_lt.mp (hpoint i)).2
  rw [hspike', sub_zero, ← hix] at hv
  have hd := hclose hx hxδ
  rw [Real.dist_eq] at hd
  linarith [(abs_lt.mp hd).1]
