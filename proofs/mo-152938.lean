import OMAStatements.S_mo_152938

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_152938.main := by
  refine ⟨fun y => y⁻¹, ?_, measure_Ioo_lt_top, ?_, ?_⟩
  · exact ContDiffOn.mono (contDiffOn_inv ℝ) (fun y hy => ne_of_gt hy.1)
  · intro H hH x hx
    have hx0 := hx.1
    refine ⟨min (x/2) (H*x/8), lt_min (by linarith) (by positivity), ?_⟩
    intro r hr hrδ
    have hb : ∀ y ∈ Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖y⁻¹‖ ≤ ENNReal.ofReal (2/x) := by
      intro y hy
      apply ENNReal.ofReal_le_ofReal
      have h1 := hy.2.1
      have h2 : |y - x| < r := by simpa [Real.dist_eq] using hy.1
      have : x/2 ≤ y := by
        have := (abs_lt.1 h2).1; have := min_le_left (x/2) (H*x/8); linarith
      rw [norm_inv, Real.norm_of_nonneg h1.le]
      rw [inv_le_comm₀ h1 (by positivity), inv_div]
      linarith
    calc (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖y⁻¹‖)
        ≤ ∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal (2/x) :=
          setLIntegral_mono measurable_const hb
      _ = ENNReal.ofReal (2/x) * volume (Metric.ball x r ∩ Ioo 0 1) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2/x) * volume (Metric.ball x r) := by
          gcongr; exact inter_subset_left
      _ = ENNReal.ofReal (2/x * (2*r)) := by
          rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
      _ < ENNReal.ofReal H := by
          rw [ENNReal.ofReal_lt_ofReal_iff hH]
          have := min_le_right (x/2) (H*x/8)
          rw [div_mul_eq_mul_div, div_lt_iff₀ hx0]; nlinarith
  · by_contra hne
    have h0 : IntegrableOn (fun y : ℝ => y⁻¹) (Ioo 0 1) := by
      refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simp only [← ofReal_norm]
      exact lt_top_iff_ne_top.2 hne
    have : IntegrableOn (fun y : ℝ => y ^ (-1:ℝ)) (Ioo 0 1) :=
      h0.congr_fun (fun y _ => (Real.rpow_neg_one y).symm) measurableSet_Ioo
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 this
    norm_num at this
