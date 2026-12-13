import OMAStatements.S_mo_337266

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_337266.main := by
  intro X _ _ x μ ν _ _ t ht ht' h
  have zero : ∀ s : Set X, MeasurableSet s → x ∉ s → μ s = 0 ∧ ν s = 0 := by
    intro s hs hx
    have e := congrArg (fun m : Measure X => m s) h.symm
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' x hs, Set.indicator_of_notMem hx, add_eq_zero,
      mul_eq_zero, ht.ne', (tsub_pos_of_lt ht').ne', false_or] using e
  have unique : ∀ ρ : Measure X, IsProbabilityMeasure ρ →
      (∀ s : Set X, MeasurableSet s → x ∉ s → ρ s = 0) → ρ = Measure.dirac x := by
    intro ρ hρ hz
    ext s hs
    by_cases hx : x ∈ s
    · rw [Measure.dirac_apply_of_mem hx]
      exact (prob_compl_eq_zero_iff hs).mp (hz _ hs.compl (by simpa using hx))
    · rw [hz s hs hx, Measure.dirac_apply' x hs, Set.indicator_of_notMem hx]
  exact ⟨unique μ inferInstance (fun s hs hx => (zero s hs hx).1),
    unique ν inferInstance (fun s hs hx => (zero s hs hx).2)⟩
