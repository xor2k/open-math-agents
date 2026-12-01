import OMAStatements.S_mo_195892

open MeasureTheory Set

/-- The pointwise maximum of the null singleton indicators indexed by `V` is the indicator of `V`. -/
theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  classical
  intro Ω _ _ μ _ _ V hV
  obtain ⟨v₀, hv₀⟩ : V.Nonempty := by
    by_contra! h
    exact hV (h ▸ MeasurableSet.empty)
  let f (v : V) : Ω → ℝ := ({(v : Ω)} : Set Ω).indicator 1
  let Z : Ω → ℝ := V.indicator 1
  have hf_bound (v : V) (x : Ω) : 0 ≤ f v x ∧ f v x ≤ 1 := by
    by_cases h : x ∈ ({(v : Ω)} : Set Ω)
    · rw [show f v x = 1 from indicator_of_mem h _]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [show f v x = 0 from indicator_of_notMem h _]
      exact ⟨le_rfl, zero_le_one⟩
  have htail : {x | 0 < Z x} = V := by
    ext x
    by_cases hx : x ∈ V <;> simp [Z, Set.indicator, hx]
  have htail_nonmeasurable : ¬ MeasurableSet {x | 0 < Z x} := htail.symm ▸ hV
  refine ⟨f, Z, ?_, hf_bound, ?_, ?_, ?_, htail_nonmeasurable⟩
  · intro v
    exact measurable_const.indicator (measurableSet_singleton (v : Ω))
  · intro v
    rw [show f v = ({(v : Ω)} : Set Ω).indicator 1 from rfl,
      integral_indicator_one (measurableSet_singleton (v : Ω))]
    simp [measureReal_def]
  · intro x
    apply IsGreatest.isLUB
    by_cases hx : x ∈ V
    · have hZ : Z x = 1 := by simp [Z, hx]
      constructor
      · exact ⟨⟨x, hx⟩, by simp [f, hZ]⟩
      · rintro _ ⟨v, rfl⟩
        exact hZ ▸ (hf_bound v x).2
    · have hZ : Z x = 0 := by simp [Z, hx]
      have hf_zero (v : V) : f v x = 0 := by
        have hne : x ≠ (v : Ω) := fun h => hx (h.symm ▸ v.property)
        simp [f, hne]
      constructor
      · exact ⟨⟨v₀, hv₀⟩, (hf_zero _).trans hZ.symm⟩
      · rintro _ ⟨v, rfl⟩
        exact (hf_zero v |>.trans hZ.symm).le
  · intro hZ
    exact htail_nonmeasurable (measurableSet_lt measurable_const hZ)
