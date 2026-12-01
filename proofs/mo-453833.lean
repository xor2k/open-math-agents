import OMAStatements.S_mo_453833

open MeasureTheory Set
open OMA.S_mo_453833 (fieldAt observations eventIndicator)

/-- Each fixed location meets the modified diagonal at a singleton of measure zero,
while the location given by the initial observation lies on the diagonal everywhere. -/
theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  classical
  intro μ X
  have hX : X = id := by
    funext ω
    simp [X, fieldAt]
  have hXMeasurable : Measurable X := hX ▸ measurable_id
  have hIndicator : Measurable eventIndicator := measurable_const.indicator measurableSet_Ioo
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hIntegrable : Integrable eventIndicator μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
  -- The second observation recovers the whole outcome.
  have hCond (loc : ℝ → ℝ) (hLoc : Measurable loc) :
      μ[eventIndicator | observations loc] = eventIndicator := by
    have hObs : observations loc = (inferInstance : MeasurableSpace ℝ) := by
      apply le_antisymm
      · exact ((measurable_id.add hLoc).prodMk hXMeasurable).comap_le
      · intro s hs
        refine ⟨Prod.snd ⁻¹' s, measurable_snd hs, ?_⟩
        ext ω
        simp [fieldAt]
    rw [hObs]
    -- adapted from `cond_full` in proofs/mo-149732.lean
    exact condExp_of_stronglyMeasurable le_rfl hIndicator.stronglyMeasurable hIntegrable
  refine ⟨fun ω => continuous_const.add continuous_id, hXMeasurable,
    fun y ω => if y = ω then 0 else eventIndicator ω, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      measurable_const (hIndicator.comp measurable_snd)
  · intro y
    rw [hCond (fun _ => y) measurable_const]
    filter_upwards [μ.ae_ne y] with ω hω using if_neg hω.symm
  · rw [hCond X hXMeasurable, hX]
    intro h
    have hZero : (fun _ : ℝ => 0) =ᵐ[μ] eventIndicator := by
      simpa using h
    have hNull : μ {ω | ¬ (0 : ℝ) = eventIndicator ω} = 0 :=
      ae_iff.mp hZero
    have hNullInterval : μ (Ioo (0 : ℝ) (1 / 2)) = 0 := by
      refine measure_mono_null ?_ hNull
      intro ω hω
      change ¬ (0 : ℝ) = eventIndicator ω
      rw [eventIndicator, indicator_of_mem hω]
      exact zero_ne_one
    have hSubset : Ioo (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := by
      intro ω hω
      exact ⟨hω.1.le, hω.2.le.trans (by norm_num)⟩
    change (volume : Measure ℝ).restrict (Icc 0 1) (Ioo 0 (1 / 2)) = 0 at hNullInterval
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hSubset,
      Real.volume_Ioo] at hNullInterval
    norm_num at hNullInterval
