import OMAStatements.S_mo_430912

theorem OMA.solution : type_of% @OMA.S_mo_430912.main := by
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, ?_⟩
  rintro ⟨D, E, V, hEmpty, _, hSucc, hOmega, hCard⟩
  have hMember : E (V 0) (V Ordinal.omega0) := by
    apply hOmega 1 (V 0)
    apply (hSucc 0 (V 0)).2
    intro y hy
    exact (hEmpty y hy).elim
  exact Cardinal.mk_ne_zero_iff.mpr ⟨⟨V 0, hMember⟩⟩ (hCard _ le_rfl)
