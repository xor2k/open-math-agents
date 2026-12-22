import OMAStatements.S_mo_18190

theorem OMA.solution : type_of% @OMA.S_mo_18190.main := by
  intro A Ω _ _ hΩ _
  refine ⟨fun a i => Finsupp.mapDomain_single, ?_⟩
  let v : Ω →₀ ℚ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have hv (i : Ω) : v i = 1 := by simp [v]
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨i⟩ := hΩ
    intro h
    simpa [h] using hv i
  · intro a
    ext i
    change Finsupp.mapDomain (MulAction.toPerm a) v i = v i
    rw [Finsupp.mapDomain_equiv_apply, hv, hv]
