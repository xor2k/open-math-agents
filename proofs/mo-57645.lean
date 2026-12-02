import OMAStatements.S_mo_57645

open MeasureTheory OMA.S_mo_57645

theorem OMA.solution : type_of% @OMA.S_mo_57645.main := by
  intro G X Y _ _ _ _ P _ hact I hImeas hImax hcomp
  constructor
  · have invariantLaw (g : G) : Measure.map I (ShiftFamily P g) = Measure.map I P := by
      rw [ShiftFamily, Measure.map_map hImeas (hact g)]
      congr 1
      exact funext (hImax.1 g)
    exact fun g h => (invariantLaw g).trans (invariantLaw h).symm
  · intro Z _ _ S hS hAncillary
    have shiftProbability (g : G) : IsProbabilityMeasure (ShiftFamily P g) :=
      Measure.isProbabilityMeasure_map (hact g).aemeasurable
    let law := Measure.map S (ShiftFamily P (1 : G))
    have : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map hS.aemeasurable
    have : IsZeroOneMeasure law := by
      constructor
      intro A hA
      have hPreimage : MeasurableSet (S ⁻¹' A) := hS hA
      have hIntegral (g : G) :
          ∫ x, (S ⁻¹' A).indicator (1 : X → ℝ) x ∂ShiftFamily P g = law.real A := by
        rw [integral_indicator_one hPreimage, measureReal_def, measureReal_def,
          ← Measure.map_apply hS hA, hAncillary g 1]
      have hConst := hcomp ((S ⁻¹' A).indicator (1 : X → ℝ)) (law.real A)
        (fun g => (integrable_const (1 : ℝ)).integrableOn.integrable_indicator hPreimage)
        hIntegral
      obtain ⟨x, hx⟩ := (hConst 1).exists
      by_cases h : S x ∈ A
      · right
        apply (ENNReal.toReal_eq_one_iff _).mp
        simpa [Set.indicator_apply, h, measureReal_def] using hx.symm
      · left
        apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top law A) ENNReal.zero_ne_top).mp
        simpa [Set.indicator_apply, h, measureReal_def] using hx.symm
    obtain ⟨z, hz⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := law)
    refine ⟨fun _ => z, measurable_const, fun g => ?_⟩
    change ∀ᵐ x ∂ShiftFamily P g, S x = z
    have hSingleton : MeasurableSet {y : Z | y = z} := measurableSet_singleton z
    rw [← ae_map_iff hS.aemeasurable hSingleton, hAncillary g 1]
    change ∀ᵐ y ∂law, y = z
    rw [hz]
    simp
