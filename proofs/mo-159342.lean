import OMAStatements.S_mo_159342
open OMA.S_mo_159342

theorem OMA.solution : type_of% @OMA.S_mo_159342.main := by
  intro A B C k1 k2 hA hB hC hk
  apply MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
