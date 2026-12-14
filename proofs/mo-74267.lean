import OMAStatements.S_mo_74267

open OMA.S_mo_74267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro h
  have h1 := h 3 (by norm_num) (fun _ => 0)
  have hdisk0 : (0 : ℂ) ∈ disk := by simp [disk]
  have hdiskhalf : (1 / 2 : ℂ) ∈ disk := by
    simp [disk]
    norm_num
  have hmaps : Set.MapsTo (fun _ : ℂ => (0 : ℂ)) disk disk := fun _ _ => hdisk0
  have hsob : Sobolev 3 (fun _ => 0) := by
    refine ⟨MeasureTheory.MemLp.zero, fun _ => 0, fun _ => 0, MeasureTheory.MemLp.zero, MeasureTheory.MemLp.zero, ?_, ?_⟩
    · intro φ _ _ _
      simp
    · intro φ _ _ _
      simp
  have hana : AnalyticOnNhd ℝ (fun _ : ℂ => (0 : ℂ)) disk := fun _ _ => analyticAt_const
  have hbel : SolvesBeltrami (fun _ => 0) (fun _ => 0) := by
    intro z _
    exact ⟨differentiableAt_const 0, by simp⟩
  obtain ⟨⟨_, _, g, _, hinv, _⟩, _⟩ := h1 hmaps hsob hana (fun _ => 0) hbel
  have eq0 := hinv.1 hdisk0
  have eqhalf := hinv.1 hdiskhalf
  simp only at eq0 eqhalf
  have hcontra : (0 : ℂ) = 1 / 2 := eq0.symm.trans eqhalf
  norm_num at hcontra
