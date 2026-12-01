import OMAStatements.S_mo_129069

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hid : @Measurable Ω Ω m₀ m id := measurable_id'' hm
  refine ⟨condDistrib Y id μ, inferInstance, ?_, ?_⟩
  · simpa only [MeasurableSpace.comap_id, id_eq] using
      condExp_ae_eq_integral_condDistrib' hid hY
  · intro A B hA hB
    simpa only [Set.preimage_id, id_eq] using
      setLIntegral_preimage_condDistrib hid hY.1.aemeasurable hB hA
