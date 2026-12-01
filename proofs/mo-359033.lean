import OMAStatements.S_mo_359033

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_359033.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _
  let c : X × Y → ℝ≥0∞ := fun z => min (Metric.infEDist z π.support) 1
  have hc : Continuous c := Metric.continuous_infEDist.min continuous_const
  have hzero (z : X × Y) : c z = 0 ↔ z ∈ π.support := by
    change min (Metric.infEDist z π.support) 1 = 0 ↔ z ∈ π.support
    simpa only [min_eq_zero, one_ne_zero, or_false] using
      (Metric.mem_iff_infEDist_zero_of_closed (x := z) π.isClosed_support).symm
  have integral_zero (γ : Measure (X × Y)) :
      (∫⁻ z, c z ∂γ) = 0 ↔ γ π.supportᶜ = 0 := by
    rw [lintegral_eq_zero_iff hc.measurable]
    change (∀ᵐ z ∂γ, c z = 0) ↔ γ π.supportᶜ = 0
    simp only [hzero, ae_iff, Set.compl_def]
  have hπ : (∫⁻ z, c z ∂π) = 0 :=
    (integral_zero π).mpr π.measure_compl_support
  refine ⟨c, hc, fun z => min_le_right _ _, hzero, ?_⟩
  intro γ _
  rw [hπ]
  exact ⟨zero_le, integral_zero γ⟩
