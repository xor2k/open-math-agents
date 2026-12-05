import OMAStatements.S_mo_312122

open MeasureTheory Set OMA.S_mo_312122

/-- Delio Mugnolo's comparison of Dirichlet forms on MathOverflow 312122,
specialized to a scalar coefficient. -/
private theorem energy_lower_bound {d : ℕ} {a u : Space d → ℝ} {m M : ℝ}
    (hm : 0 < m) (ha : Measurable a)
    (hbounds : ∀ᵐ x ∂volume.restrict (Ball d), m ≤ a x ∧ a x ≤ M)
    (hu : ContDiff ℝ ⊤ u) :
    m * energy (fun _ : Space d => 1) u ≤ energy a u := by
  let g : Space d → ℝ := fun x => ‖fderiv ℝ u x‖ ^ 2
  have hg : Continuous g := (hu.continuous_fderiv (by simp)).norm.pow 2
  have hg_int : IntegrableOn g (Ball d) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space d) 1)).mono_set
      Metric.ball_subset_closedBall
  have ha_int : IntegrableOn (fun x => a x * g x) (Ball d) volume := by
    refine (hg_int.const_mul M).mono_nonneg (ha.mul hg.measurable).aestronglyMeasurable ?_ ?_
    · filter_upwards [hbounds] with x hx
      exact mul_nonneg (hm.le.trans hx.1) (sq_nonneg _)
    · filter_upwards [hbounds] with x hx
      exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have hcompare := integral_mono_ae (hg_int.const_mul m) ha_int (by
    filter_upwards [hbounds] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _))
  rw [integral_const_mul] at hcompare
  simpa only [energy, one_mul, g] using hcompare

theorem OMA.solution : type_of% @OMA.S_mo_312122.main := by
  intro d _ a m M C hm hC ha hbounds hP hTest
  refine ⟨div_pos hm hC, ?_⟩
  unfold bottom
  apply le_csInf
  · obtain ⟨u, hu⟩ := hTest
    exact ⟨energy a u, u, hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hP' : 1 / C ≤ energy (fun _ : Space d => 1) u :=
      (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hP u hu)
    calc
      m / C = m * (1 / C) := (mul_one_div m C).symm
      _ ≤ m * energy (fun _ : Space d => 1) u := mul_le_mul_of_nonneg_left hP' hm.le
      _ ≤ energy a u := energy_lower_bound hm ha hbounds hu.1
