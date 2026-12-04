import OMAStatements.S_mo_237367
open OMA.S_mo_237367
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_237367.main := by
  intro Ω _ θ
  refine ⟨Prod.snd, measurable_snd, ?_, fun _ _ _ => rfl⟩
  intro μ hμ
  have hm : Measurable Real.toNNReal := by fun_prop
  have : IsProbabilityMeasure (expMeasure 1) := by
    unfold expMeasure
    exact isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have : IsProbabilityMeasure clockMeasure := by
    exact Measure.isProbabilityMeasure_map hm.aemeasurable
  constructor
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    change (μ.prod clockMeasure) (s ×ˢ t) = _
    rw [← Measure.map_apply measurable_fst hs, ← Measure.map_apply measurable_snd ht,
      Measure.map_fst_prod, Measure.map_snd_prod, Measure.prod_prod]
    simp only [measure_univ, one_smul]
  · intro a
    change (μ.prod clockMeasure) (Prod.snd ⁻¹' Set.Ioi a) = _
    rw [← Measure.map_apply measurable_snd measurableSet_Ioi, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    rw [clockMeasure, Measure.map_apply hm measurableSet_Ioi]
    have hpre : Real.toNNReal ⁻¹' Set.Ioi a = Set.Ioi (a : ℝ) := by
      ext x
      exact Real.lt_toNNReal_iff_coe_lt
    rw [hpre, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
    have hpdf : (∫⁻ x in Set.Ioi (a : ℝ), gammaPDF 1 1 x) =
        ∫⁻ x in Set.Ioi (a : ℝ), ENNReal.ofReal (Real.exp (-x)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := a.coe_nonneg.trans (le_of_lt hx)
      simp [gammaPDF, gammaPDFReal, hx0, Real.Gamma_one]
    rw [hpdf]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi (a : ℝ))
      (ae_of_all _ (fun x => (Real.exp_pos (-x)).le)), integral_exp_neg_Ioi]
