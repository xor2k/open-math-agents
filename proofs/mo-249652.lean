import OMAStatements.S_mo_249652
open OMA.S_mo_249652
open MeasureTheory Set
open scoped ENNReal

lemma oma249652_integrable_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {u : ℝ → E} {k : ℝ → ℝ} (hk : Continuous k)
    (hu : Integrable u (volume.restrict (Ioo a b))) :
    Integrable (fun t => k t • u t) (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hk.norm).bddAbove (α := ℝ)
  refine (hu.norm.const_mul C).mono' (hk.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩) (norm_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_249652.main := by
  intro a b hab I strip g dg hg f fg dfg h
  let P : SpaceH2Coordinates →L[ℝ] SpaceL2 :=
    (ContinuousLinearMap.snd ℝ SpaceL2 SpaceL2).comp
      (ContinuousLinearMap.snd ℝ SpaceL2 (SpaceL2 × SpaceL2))
  have hP (z : SpaceH2Coordinates) : P z = spatialLaplacian z := rfl
  obtain ⟨hu, hv, hw⟩ := h.2.1
  refine ⟨fun t => spatialLaplacian (dfg t), ⟨?_, ?_, ?_⟩, Filter.EventuallyEq.rfl⟩
  · simp only [← hP]
    exact MemLp.continuousLinearMap_comp hu P
  · simp only [← hP]
    exact MemLp.continuousLinearMap_comp hv P
  · intro φ
    have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    change MemLp fg 2 (volume.restrict (Ioo a b)) at hu
    change MemLp dfg 2 (volume.restrict (Ioo a b)) at hv
    have hleft := oma249652_integrable_smul (φ.contDiff.continuous_deriv (by simp))
      (hu.integrable (by norm_num))
    have hright := oma249652_integrable_smul φ.contDiff.continuous
      (hv.integrable (by norm_num))
    have hh := congrArg P (hw φ)
    change
      P (∫ x in Ioo a b, deriv (⇑φ) x • fg x ∂volume) =
        P (-(∫ x in Ioo a b, φ x • dfg x ∂volume)) at hh
    rw [map_neg, ← P.integral_comp_comm hleft, ← P.integral_comp_comm hright] at hh
    simp only [map_smul] at hh
    change
      (∫ x in Ioo a b, deriv (⇑φ) x • spatialLaplacian (fg x) ∂volume) =
        -(∫ x in Ioo a b, φ x • spatialLaplacian (dfg x) ∂volume)
    simpa only [hP] using hh
