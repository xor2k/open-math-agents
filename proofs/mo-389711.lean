import OMAStatements.S_mo_389711
open OMA.S_mo_389711
open MeasureTheory Metric Set

lemma mo389711_torus_volume : volume (univ : Set Torus) = 1 := by
  change (volume.prod volume) (univ : Set Torus) = 1
  rw [← univ_prod_univ, Measure.prod_prod, UnitAddCircle.measure_univ, mul_one]

lemma mo389711_ball_volume : volume (ball (0 : Plane) 1) = ENNReal.ofReal Real.pi := by
  rw [EuclideanSpace.volume_ball]
  norm_num [Real.Gamma_two, Real.sq_sqrt Real.pi_pos.le]

theorem OMA.solution : type_of% @OMA.S_mo_389711.main := by
  intro p h
  obtain ⟨f, _, _, hvol⟩ := h
  have heq := hvol (ball (0 : Plane) 1) isOpen_ball.measurableSet Subset.rfl
  have hle : volume (ball (0 : Plane) 1) ≤ 1 := by
    rw [← heq, ← mo389711_torus_volume]
    exact measure_mono (subset_univ _)
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hlt : (1 : ENNReal) < ENNReal.ofReal Real.pi := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hpi
  rw [mo389711_ball_volume] at hle
  exact (not_lt_of_ge hle) hlt
