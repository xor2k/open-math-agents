import OMAStatements.S_mo_284862

theorem OMA.solution : type_of% @OMA.S_mo_284862.main := by
  intro k _ _ _ X G _ htrans
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨q, hqp⟩ := exists_ne p
  obtain ⟨g, hg⟩ := htrans p q
  exact hqp (hg.symm.trans (hp g.val))
