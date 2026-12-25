import OMAStatements.S_mo_405826

theorem OMA.solution : type_of% @OMA.S_mo_405826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ mul hc hd e he hj
    have h0 : ∀ a, mul a 0 = 0 := by
      intro a
      have h := hd a 0 0
      rw [add_zero] at h
      have h2 : mul a 0 + 0 = mul a 0 + mul a 0 := by rw [add_zero]; exact h
      exact (add_left_cancel h2).symm
    obtain ⟨γ⟩ := hj
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨0, ⟨?_⟩⟩
    exact
      { toFun := fun p => mul p.2 (γ p.1)
        continuous_toFun := hc.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
        map_zero_left := fun x => by simp [he]
        map_one_left := fun x => by simp [h0] }
  · intro G _
    exact ⟨fun _ b => b, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · intro G H K _ _
    exact ⟨Monoid.CoprodI.lift⟩
