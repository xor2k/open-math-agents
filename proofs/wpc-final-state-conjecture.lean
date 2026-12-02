import OMAStatements.S_wpc_final_state_conjecture

open OMA.S_wpc_final_state_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_final_state_conjecture.main) := by
  intro h
  let model : PhysicalModel :=
    { Data := Unit
      isGeneric := fun _ => True
      isAsymptoticallyFlat := fun _ => True
      isVacuum := fun _ => True
      evolvesTo := fun _ _ => False }
  obtain ⟨_, hevolves, _⟩ := h model () ⟨True.intro, True.intro, True.intro⟩
  exact hevolves
