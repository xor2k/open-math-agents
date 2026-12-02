import OMAStatements.S_mo_434832

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  cases n with
  | zero => simp [Nat.totient_zero]
  | succ n =>
      rw [← ZMod.card_units_eq_totient (n + 1)]
      exact orderOf_dvd_card
