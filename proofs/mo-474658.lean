import OMAStatements.S_mo_474658
open OMA.S_mo_474658
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

lemma mo474658_bridge_injective : Function.Injective bridgePath := by
  intro x y h
  have hxy := congrArg (fun p : Paths => p.val 0) h
  change (if (0 : unitInterval) < 1 then x else 0) =
    (if (0 : unitInterval) < 1 then y else 0) at hxy
  have h01 : (0 : unitInterval) < 1 := by
    change (0 : ℝ) < 1
    norm_num
  simpa only [if_pos h01] using hxy

lemma mo474658_bridge_singleton [MetricSpace Paths] [MeasurableSpace Paths]
    [BorelSpace Paths] (hm : Measurable bridgePath) (b : Paths) :
    (bridgeLaw hm : Measure Paths) {b} = 0 := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (1 / 4), inferInstance⟩
  change ((ν.map hm.aemeasurable : ProbabilityMeasure Paths) : Measure Paths) {b} = 0
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm (measurableSet_singleton b)]
  change gaussianReal 0 (1 / 4) (bridgePath ⁻¹' {b}) = 0
  by_cases h : ∃ z, bridgePath z = b
  · obtain ⟨z, rfl⟩ := h
    have hs : bridgePath ⁻¹' {bridgePath z} = {z} := by
      ext w
      exact ⟨fun hw => mo474658_bridge_injective hw, fun hw => congrArg bridgePath hw⟩
    rw [hs]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num) (measure_singleton z)
  · have hs : bridgePath ⁻¹' {b} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact h ⟨z, hz⟩
    rw [hs, measure_empty]

theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro _ _ _ _ hm
  dsimp only
  refine ⟨fun _ => measurable_const,
    Filter.Eventually.of_forall (fun _ => tendsto_const_nhds), ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, hY, hB, hKm, hKl, ht⟩
  let μ := bridgeLaw hm
  let : MeasurableSpace (ProbabilityMeasure Paths) := borel _
  let : BorelSpace (ProbabilityMeasure Paths) := ⟨rfl⟩
  have hconst (n : ℕ) : ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ := by
    have H := hKl n
    have hmap := H.map_eq
    change Measure.map (fun ω => Kstar n (fun i => Y ω i.val)) Q =
      Measure.map (fun _ => μ) sampleLaw at hmap
    have hs : MeasurableSet ({μ}ᶜ : Set (ProbabilityMeasure Paths)) :=
      (measurableSet_singleton μ).compl
    rw [ae_iff]
    change Q ((fun ω => Kstar n (fun i => Y ω i.val)) ⁻¹' {μ}ᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable H.aemeasurable hs, hmap, Measure.map_const]
    simp [Measure.dirac_apply' _ hs]
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by
    dsimp [r]
    positivity
  obtain ⟨ω, hω, hωt⟩ :=
    ((ae_all_iff.mpr hconst).and (ae_all_iff.mpr (fun k => ht (r k) (hr k)))).exists
  let A (k : ℕ) : Set Paths := {f | r k < dist f (B ω)}
  have hzero (k : ℕ) : (μ : Measure Paths) (A k) = 0 := by
    have h : Tendsto
        (fun n => (Kstar n (fun i => Y ω i.val) : Measure Paths) (A k))
        atTop (𝓝 0) := hωt k
    simp only [hω] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  have hcover : (Set.univ : Set Paths) = {B ω} ∪ ⋃ k, A k := by
    symm
    apply Set.eq_univ_of_forall
    intro f
    by_cases h : f = B ω
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr h)
      exact Or.inr (mem_iUnion.mpr ⟨k, hk⟩)
  have hnull : (μ : Measure Paths) Set.univ = 0 := by
    rw [hcover]
    exact measure_union_null (mo474658_bridge_singleton hm (B ω)) (measure_iUnion_null hzero)
  simp at hnull
