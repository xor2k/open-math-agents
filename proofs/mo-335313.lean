import OMAStatements.S_mo_335313

open MeasureTheory Set
open scoped NNReal ENNReal

namespace OMA.P_mo_335313

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]

private theorem intervalIntegrable_ae (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) (X : ℝ≥0 → Ω → E)
    (hX : IsStronglyPredictable 𝓕 X) (C : ℝ≥0)
    (hC : ∀ t ≤ T, ∫⁻ ω, ‖X t ω‖ₑ ∂P ≤ C) :
    ∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => X s.toNNReal ω) volume 0 T := by
  let _ : MeasurableSpace Ω := m
  have hle : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (𝓕.le _ A hA))
      (fun _ A hA => measurableSet_Ioi.prod (𝓕.le _ A hA))
  have hX' : StronglyMeasurable[𝓕.predictable] (Function.uncurry X) := hX
  let f : ℝ × Ω → E := fun p => X p.1.toNNReal p.2
  have hf : StronglyMeasurable f :=
    (hX'.mono hle).comp_measurable
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let μ : Measure ℝ := volume.restrict (Ioc 0 (T : ℝ))
  have hfinite : Integrable f (μ.prod P) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hf.enorm.aemeasurable]
    calc
      (∫⁻ s, ∫⁻ ω, ‖f (s, ω)‖ₑ ∂P ∂μ) ≤ ∫⁻ _, (C : ℝ≥0∞) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        exact hC _ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ univ)
  filter_upwards [hfinite.prod_left_ae] with ω hω
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hω

variable [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]

private theorem predictable_intervalIntegral
    (𝓕 : Filtration ℝ≥0 m) (T : ℝ≥0) (X : ℝ≥0 → Ω → E)
    (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕
      (fun (t : ℝ≥0) (ω : Ω) => ∫ s in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), X s.toNNReal ω) := by
  classical
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have ht : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
    apply measurable_of_Ioi
    intro i
    have he : Prod.fst ⁻¹' Ioi i = Ioi i ×ˢ (univ : Set Ω) := by
      ext p
      simp
    rw [he]
    exact measurableSet_predictable_Ioi_prod MeasurableSet.univ
  let D : Set ((ℝ≥0 × Ω) × ℝ) :=
    {p | p.2 ∈ Ioc 0 ((min p.1.1 T : ℝ≥0) : ℝ)}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_coe_nnreal_real.comp ((ht.comp measurable_fst).min measurable_const)))
  let g : D → ℝ≥0 × Ω := fun p => (p.1.2.toNNReal, p.1.1.2)
  -- A generator based at i contributes only when i precedes the output time.
  have hg : Measurable g := by
    change @Measurable D (ℝ≥0 × Ω) _ 𝓕.predictable g
    apply measurable_generateFrom
    rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · have he : g ⁻¹' ({⊥} ×ˢ A) = ∅ := by
        ext p
        simp [g, (Real.toNNReal_pos.mpr p.2.1).ne']
      rw [he]
      exact MeasurableSet.empty
    · have he : g ⁻¹' (Ioi i ×ˢ A) =
          Subtype.val ⁻¹' ((Ioi i ×ˢ A) ×ˢ {s : ℝ | (i : ℝ) < s}) := by
        ext p
        have hst : p.1.2 ≤ (p.1.1.1 : ℝ) :=
          p.2.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))
        simp only [g, mem_preimage, mem_prod, mem_Ioi, mem_ofPred_eq,
          Real.lt_toNNReal_iff_coe_lt]
        constructor
        · rintro ⟨his, hω⟩
          exact ⟨⟨NNReal.coe_lt_coe.mp (his.trans_le hst), hω⟩, his⟩
        · rintro ⟨⟨_, hω⟩, his⟩
          exact ⟨his, hω⟩
      rw [he]
      exact measurable_subtype_coe
        ((measurableSet_predictable_Ioi_prod hA).prod (measurableSet_Ioi (a := (i : ℝ))))
  have hXm : Measurable (Function.uncurry X) := hX.measurable
  let F : ((ℝ≥0 × Ω) × ℝ) → E :=
    D.indicator (fun p => X p.2.toNNReal p.1.2)
  have hF : StronglyMeasurable F := by
    apply Measurable.stronglyMeasurable
    have he : F = fun p => if p ∈ D then X p.2.toNNReal p.1.2 else 0 := by
      funext p
      by_cases hp : p ∈ D <;> simp [F, hp]
    rw [he]
    exact (hXm.comp hg).dite (g := fun _ => 0) measurable_const hD
  have hInt := hF.integral_prod_right' (ν := (volume : Measure ℝ))
  change StronglyMeasurable (fun p : ℝ≥0 × Ω =>
    ∫ s in (0 : ℝ)..((min p.1 T : ℝ≥0) : ℝ), X s.toNNReal p.2)
  convert hInt using 1
  ext p
  rw [intervalIntegral.integral_of_le (min p.1 T).coe_nonneg,
    ← integral_indicator measurableSet_Ioc]
  rfl

end OMA.P_mo_335313

theorem OMA.solution : type_of% @OMA.S_mo_335313.main := by
  intro Ω m P hP 𝓕 E hE hℝ hComplete hSep T X hX ⟨C, hC⟩
  exact ⟨OMA.P_mo_335313.intervalIntegrable_ae P 𝓕 T X hX C hC,
    OMA.P_mo_335313.predictable_intervalIntegral 𝓕 T X hX⟩
