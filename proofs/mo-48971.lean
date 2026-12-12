import OMAStatements.S_mo_48971

open MeasureTheory
open OMA.S_mo_48971 (boundaryMix)

theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro X _ _ P a b hab hP hPa hPb
  refine ⟨fun p hp0 hp1 => ⟨?_, ?_⟩, fun p q hp0 _ hq0 _ h => ?_⟩
  · refine ⟨?_⟩
    simp only [boundaryMix, Measure.coe_add, Measure.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
    simp
  · ext s hs
    simp only [boundaryMix]
    rw [Measure.bind_apply hs hP.aemeasurable, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure]
    have hmeas : Measurable fun x => P x s := (Measure.measurable_coe hs).comp hP
    rw [lintegral_dirac' _ hmeas, lintegral_dirac' _ hmeas, hPa, hPb]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have eval (r : ℝ) : boundaryMix a b r {a} = ENNReal.ofReal r := by
      simp [boundaryMix, Measure.dirac_apply' _ (measurableSet_singleton a),
        Set.indicator_apply, hab.symm]
    have h_eval : boundaryMix a b p {a} = boundaryMix a b q {a} :=
      congrArg (fun μ : Measure X => μ {a}) h
    rw [eval p, eval q] at h_eval
    exact (ENNReal.ofReal_eq_ofReal_iff hp0 hq0).mp h_eval
