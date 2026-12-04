import OMAStatements.S_mo_486723

open OMA.S_mo_486723

theorem OMA.solution : type_of% @OMA.S_mo_486723.main := by
  rintro ⟨η, hη, hflow⟩
  have hzero : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp
  have hc : ContinuousOn (fun x : ℂ => η x * x) (Metric.closedBall 0 1) :=
    hη.continuousOn.mul continuousOn_id
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hc 0 hzero) 1 zero_lt_one
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hnorm : ‖(r : ℂ)‖ = r := by
    simp [Real.norm_eq_abs, abs_of_pos hr]
  have hmem : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    exact hr1.le
  have hdist : dist (r : ℂ) 0 < δ := by
    rwa [dist_zero_right, hnorm]
  have hsmall := hnear hmem hdist
  have hval : η (r : ℂ) * (r : ℂ) = -1 := by
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h := hflow r hr hr1 (1 : ℂ) (by simp)
    rw [mul_one] at h
    rw [h, neg_mul, div_mul_cancel₀ _ hn]
  change dist (η (r : ℂ) * (r : ℂ)) (η 0 * 0) < 1 at hsmall
  rw [hval, mul_zero, dist_zero_right, norm_neg, norm_one] at hsmall
  exact (lt_irrefl (1 : ℝ)) hsmall
