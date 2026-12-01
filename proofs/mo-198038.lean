import OMAStatements.S_mo_198038

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  classical
  intro Ω _ μ _ A hA c d U V hU hV hVzero
  have hcU := hU.const_mul c
  have hdV := hV.const_mul d
  -- The integral of V on the complement of A is the negative of its integral on A.
  have hPayoff :
      OMA.S_mo_198038.payoff μ A c d U V = ∫ ω in A, c * U ω - d * V ω ∂μ := by
    rw [OMA.S_mo_198038.payoff, integral_piecewise hA hcU.integrableOn hdV.integrableOn,
      setIntegral_compl hA hdV, integral_const_mul d V, hVzero, mul_zero,
      integral_sub hcU.integrableOn hdV.integrableOn, zero_sub, sub_eq_add_neg]
  refine ⟨hPayoff, ?_, ?_⟩
  · intro hEqual
    rw [hPayoff, integral_sub hcU.integrableOn hdV.integrableOn,
      integral_const_mul c U, integral_const_mul d V, hEqual, sub_mul]
  · intro Z z hZmeas hZ hMass
    let B : Set Ω := {ω | z ≤ Z ω}
    have hB : MeasurableSet B := measurableSet_le measurable_const hZmeas
    let f : Ω → ℝ := fun ω => Z ω - z
    have hf : Integrable f μ := hZ.sub (integrable_const z)
    -- The upper tail retains every positive value of the shifted score and discards every negative one.
    have hCompare : (∫ ω in A, f ω ∂μ) ≤ ∫ ω in B, f ω ∂μ := by
      rw [← integral_indicator hA, ← integral_indicator hB]
      apply integral_mono (hf.indicator hA) (hf.indicator hB)
      intro ω
      by_cases hωB : ω ∈ B
      · have hNonneg : 0 ≤ f ω := sub_nonneg.mpr hωB
        by_cases hωA : ω ∈ A <;> simp [hωA, hωB, hNonneg]
      · have hNonpos : f ω ≤ 0 := sub_nonpos.mpr (le_of_lt (lt_of_not_ge hωB))
        by_cases hωA : ω ∈ A <;> simp [hωA, hωB, hNonpos]
    have hShift (S : Set Ω) :
        (∫ ω in S, f ω ∂μ) = (∫ ω in S, Z ω ∂μ) - μ.real S * z := by
      change (∫ ω in S, Z ω - z ∂μ) = _
      rw [integral_sub hZ.integrableOn (integrable_const z), setIntegral_const, smul_eq_mul]
    rw [hShift A, hShift B, hMass] at hCompare
    exact (sub_le_sub_iff_right _).mp hCompare
