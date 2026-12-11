import OMAStatements.S_mo_349838

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ _ _
  have hp : Function.Periodic (fun _ : ℝ => (1 : ℝ)) (2 * Real.pi) := by
    intro x
    rfl
  have hn : (fun _ : ℝ => (1 : ℝ)) ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) = 0 := congr_fun h 0
    norm_num at h0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨f, _, _, _, hf⟩
    simpa using hf 0
  · intro hθ
    refine ⟨fun _ => 1, hp, contDiff_const, hn, ?_⟩
    intro h
    simp [intervalIntegral.integral_mul_const, hθ]
  · rintro ⟨f, _, _, _, hf⟩
    simpa using hf 0
  · intro hθ
    refine ⟨fun _ => 1, hp, analyticOnNhd_const, hn, ?_⟩
    intro h
    simp [intervalIntegral.integral_mul_const, hθ]
