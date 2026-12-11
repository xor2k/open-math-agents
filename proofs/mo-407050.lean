import OMAStatements.S_mo_407050

theorem OMA.solution : type_of% @OMA.S_mo_407050.main := by
  refine ⟨isCompact_univ, fun ε hε x => by simp [hε], ?_, ?_⟩
  · have h : LinearMap.ker OMA.S_mo_407050.dirac = ⊤ := by
      simp [OMA.S_mo_407050.dirac]
    rw [h, finrank_top]
    rw [Module.finrank_pi_fintype]
    simp [finrank_euclideanSpace]
  · rintro ⟨σ, -, h1, h0⟩
    have : σ = 0 := funext fun u => by cases u; exact h0
    simp [this] at h1
