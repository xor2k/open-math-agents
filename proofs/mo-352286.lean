import OMAStatements.S_mo_352286

open OMA.S_mo_352286

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352286.main) := by
  intro h
  obtain ⟨n, s, ⟨e⟩⟩ := h 0 1 ⟨1, by simp [totalChernPoint]⟩
  have hrank : s = n + 1 + s := by
    simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Nat.zero_add] using e.finrank_eq
  omega
