import OMAStatements.S_mo_364094

theorem OMA.solution : type_of% @OMA.S_mo_364094.main := by
  intro n G hG
  have h := @SimpleGraph.isTree_iff_connected_and_card (Fin n) G _
  simp only [SimpleGraph.isTree_iff, hG, true_and, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h
