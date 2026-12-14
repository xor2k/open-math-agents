import OMAStatements.S_mo_175940

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_175940.main) := by
  intro h
  let K := ULift.{_} ℚ
  obtain ⟨I, _, ⟨e⟩⟩ := (h K K).1 (K × K)
  have hle := Submodule.finrank_le I
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self] at hle
  omega
