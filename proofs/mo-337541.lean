import OMAStatements.S_mo_337541

open OMA.S_mo_337541
open MeasureTheory Set

private lemma mo337541_measurable : Measurable target := by
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

private lemma mo337541_zero :
    inputLaw.map target ({0} : Set ℝ) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.map_apply mo337541_measurable (measurableSet_singleton 0)]
  rw [inputLaw, Measure.restrict_apply (mo337541_measurable (measurableSet_singleton 0))]
  have h : target ⁻¹' ({0} : Set ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc, mem_Ico, target]
    by_cases hx : x < (1 / 2 : ℝ)
    · have hle : x ≤ 1 := by linarith
      rw [if_pos hx]
      simp only [eq_self, true_and]
      exact ⟨fun h => ⟨h.1, hx⟩, fun h => ⟨h.1, hle⟩⟩
    · rw [if_neg hx]
      simp only [one_ne_zero, false_and, false_iff]
      exact fun h => hx h.2
  rw [h, Real.volume_Ico]
  ring_nf

private lemma mo337541_one :
    inputLaw.map target ({1} : Set ℝ) = ENNReal.ofReal (1 / 2) := by
  rw [Measure.map_apply mo337541_measurable (measurableSet_singleton 1)]
  rw [inputLaw, Measure.restrict_apply (mo337541_measurable (measurableSet_singleton 1))]
  have h : target ⁻¹' ({1} : Set ℝ) ∩ Icc 0 1 = Icc (1 / 2) 1 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc, target]
    by_cases hx : x < (1 / 2 : ℝ)
    · rw [if_pos hx]
      simp only [zero_ne_one, false_and, false_iff]
      exact fun h => (not_le_of_gt hx) h.1
    · have hle : (1 / 2 : ℝ) ≤ x := le_of_not_gt hx
      have hnonneg : 0 ≤ x := by linarith
      rw [if_neg hx]
      simp only [eq_self, true_and]
      exact ⟨fun h => ⟨hle, h.2⟩, fun h => ⟨hnonneg, h.2⟩⟩
  rw [h, Real.volume_Icc]
  ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_337541.main := by
  refine ⟨mo337541_measurable, ⟨?_⟩, ?_⟩
  · rw [inputLaw, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  intro p
  have hp : Measurable (fun x : ℝ => p.eval x) := p.continuous.measurable
  by_cases h : p = 0
  · subst p
    refine ⟨{1}, measurableSet_singleton 1, ?_⟩
    rw [mo337541_one, Measure.map_apply hp (measurableSet_singleton 1)]
    simp
  · refine ⟨{0}, measurableSet_singleton 0, ?_⟩
    have hz : (inputLaw.map (fun x => p.eval x)) ({0} : Set ℝ) = 0 := by
      rw [Measure.map_apply hp (measurableSet_singleton 0)]
      rw [inputLaw, Measure.restrict_apply (hp (measurableSet_singleton 0))]
      have hf : (p.eval ⁻¹' ({0} : Set ℝ)).Finite := by
        change {x : ℝ | p.eval x = 0}.Finite
        simpa [Polynomial.IsRoot] using p.finite_setOfPred_isRoot h
      exact measure_mono_null inter_subset_left (hf.measure_zero volume)
    rw [mo337541_zero, hz]
    simp
