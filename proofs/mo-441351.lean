import OMAStatements.S_mo_441351

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x ↦ -x, 0, measurable_neg, ?_⟩
  have hObservation : OMA.S_mo_441351.observation (fun x ↦ -x) 0 = fun _ ↦ 0 := by
    funext g
    simp [OMA.S_mo_441351.observation]
  rintro ⟨K, hK⟩
  obtain ⟨hMeasurable, hIntegral⟩ := hK (Icc 0 1) measurableSet_Icc
  rw [hObservation, lintegral_map hMeasurable measurable_const, lintegral_const,
    Real.volume_univ] at hIntegral
  by_cases hZero : K 0 (Icc 0 1) = 0 <;> simp [hZero] at hIntegral
