import OMAStatements.S_mo_349838

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ _ _
  have hnonzero : (fun _ : ℝ => (1 : ℝ)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  have hconstant
      (hzero : (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0)
      (h : ℕ) :
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * 1) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_mul_const, hzero, zero_mul]
  constructor
  · constructor
    · rintro ⟨f, _, _, _, hf⟩
      simpa using hf 0
    · intro hzero
      exact ⟨fun _ => 1, fun _ => rfl, contDiff_const, hnonzero, hconstant hzero⟩
  · constructor
    · rintro ⟨f, _, _, _, hf⟩
      simpa using hf 0
    · intro hzero
      exact ⟨fun _ => 1, fun _ => rfl, analyticOnNhd_const, hnonzero, hconstant hzero⟩
