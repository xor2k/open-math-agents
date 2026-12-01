import OMAStatements.S_mo_35343

open OMA.S_mo_35343 MeasureTheory Filter Set
open scoped ENNReal Topology

private noncomputable def indicatorMult (s : Set ℝ) (hs : MeasurableSet s) : Mult := by
  classical
  exact ⟨s.indicator (fun _ => (1 : ℂ)), measurable_const.indicator hs,
    ⟨1, Eventually.of_forall fun t => by
      by_cases ht : t ∈ s <;> simp [ht]⟩⟩

private lemma strong_indicator {s : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (s n))
    (hμ : Tendsto (μ ∘ s) atTop (𝓝 0)) :
    Strong (map (fun n => indicatorMult (s n) (hs n)) atTop) := by
  classical
  intro w hw _
  rw [tendsto_map'_iff]
  refine (hw.tendsto_setIntegral_nhds_zero hμ).congr fun n => ?_
  rw [← integral_indicator (hs n)]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ s n <;> simp [indicatorMult, ht]

private lemma exists_small_pieces {s : Set ℝ} (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ pieces : ℕ → Set ℝ, (∀ n, MeasurableSet (pieces n)) ∧ (∀ n, pieces n ⊆ s) ∧
      (∀ n, 0 < μ (pieces n)) ∧ Tendsto (μ ∘ pieces) atTop (𝓝 0) := by
  have hν : μ.restrict s ≠ 0 := Measure.measure_univ_pos.mp (by simpa using hpos)
  obtain ⟨x, hx⟩ := Measure.nonempty_support hν
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  refine ⟨fun n => Metric.ball x (r n) ∩ s, fun n => Metric.isOpen_ball.measurableSet.inter hs,
    fun _ => inter_subset_right, fun n => ?_, ?_⟩
  · rw [← Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x (by
      dsimp [r]
      positivity))
  · have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hbound : Tendsto (fun n => ENNReal.ofReal (2 * r n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ => zero_le) fun n => ?_
    calc
      μ (Metric.ball x (r n) ∩ s) ≤ volume (Metric.ball x (r n)) :=
        (measure_mono inter_subset_left).trans (Measure.restrict_le_self _)
      _ = ENNReal.ofReal (2 * r n) := Real.volume_ball x (r n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_35343.main) := by
  classical
  rintro ⟨F, hF⟩
  let one : Mult := ⟨fun _ => 1, measurable_const,
    ⟨1, Eventually.of_forall fun _ => by simp⟩⟩
  have hStrict : Strict F (pure one) := by
    intro a ha ε hε
    apply eventually_pure.mpr
    change ∀ᵐ t ∂μ, ‖a.val t * 1‖ ≤ ε
    simp only [mul_one]
    by_contra h
    let s : Set ℝ := {t | ε < ‖a.val t‖}
    have hs : MeasurableSet s := measurableSet_lt measurable_const a.2.1.norm
    have hpos : 0 < μ s := by
      have hnull : μ s ≠ 0 := by
        simpa only [ae_iff, not_le] using h
      exact pos_iff_ne_zero.mpr hnull
    obtain ⟨pieces, hm, hsub, hp, hμ⟩ := exists_small_pieces hs hpos
    have htest := (hF _).mp (strong_indicator hm hμ) a ha ε hε
    obtain ⟨n, hn⟩ := (eventually_map.mp htest).exists
    have hnull : μ {t | ε < ‖a.val t * (indicatorMult (pieces n) (hm n)).val t‖} = 0 := by
      simpa only [ae_iff, not_le] using hn
    refine (hp n).ne' (measure_mono_null (fun t ht => ?_) hnull)
    have hlt : ε < ‖a.val t‖ := hsub n ht
    simpa [indicatorMult, ht] using hlt
  let test (f : Mult) : ℝ := ∫ t, (1 : ℝ) * ‖f.val t‖ ^ 2 ∂μ
  have hStrong : Tendsto test (pure one) (𝓝 0) :=
    (hF _).mpr hStrict _ (integrable_const 1) (Eventually.of_forall fun _ => zero_le_one)
  have hzero : test one = 0 := tendsto_nhds_unique (tendsto_pure_nhds test one) hStrong
  have hone : μ Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  simp [test, one, integral_const, Measure.real, hone] at hzero
