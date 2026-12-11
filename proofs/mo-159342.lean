import OMAStatements.S_mo_159342

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 k2 hA hB hC hk
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (OMA.S_mo_159342.grid A B C ≃g OMA.S_mo_159342.grid A B C)
    (Set.powersetCard ((Fin A × Fin B) × Fin C) k1)
