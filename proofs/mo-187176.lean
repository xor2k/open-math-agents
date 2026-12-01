import OMAStatements.S_mo_187176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187176.main) := by
  intro h
  have selfPower : Nonempty (Empty ≃ₜ (Bool → Empty)) := ⟨Homeomorph.empty⟩
  obtain ⟨A, _, ⟨J, ⟨e⟩⟩, hAtomic⟩ := h Empty ⟨Bool, inferInstance, selfPower⟩
  -- Any point of the factor would give a constant function in the empty power.
  have : IsEmpty A := ⟨fun a => (e.symm (fun _ : J => a)).elim⟩
  exact hAtomic ⟨Empty, inferInstance, Bool, inferInstance, ⟨Homeomorph.empty⟩⟩
