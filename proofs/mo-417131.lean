import OMAStatements.S_mo_417131

open OMA.S_mo_417131

theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hV, hdeck, htangent, hunit⟩
  let f : ℝ → ℝ := fun x => (V (x, 0)).2
  have hf : Continuous f :=
    continuous_snd.comp (hV.comp (continuous_id.prodMk continuous_const))
  have hend : f 1 = -f 0 := by
    have h := congrArg Prod.snd (hdeck (0, 0))
    simpa [f, deck, linearPart] using h
  have hnonzero (x : ℝ) : f x ≠ 0 := by
    intro hz
    have h := hunit (x, 0)
    have hz' : (V (x, 0)).2 = 0 := hz
    norm_num [htangent (x, 0), hz'] at h
  have zero_between (g : ℝ → ℝ) (hg : Continuous g)
      (h0 : g 0 ≤ 0) (h1 : 0 ≤ g 1) : ∃ x, g x = 0 := by
    have hz : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨h0, h1⟩
    obtain ⟨x, _, hx⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hg.continuousOn hz
    exact ⟨x, hx⟩
  by_cases h : f 0 ≤ 0
  · obtain ⟨x, hx⟩ := zero_between f hf h (by linarith)
    exact hnonzero x hx
  · obtain ⟨x, hx⟩ := zero_between (fun x => -f x) hf.neg
      (by linarith) (by linarith)
    exact hnonzero x (by linarith)
