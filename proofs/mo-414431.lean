import OMAStatements.S_mo_414431

open OMA.S_mo_414431

theorem OMA.solution : type_of% @OMA.S_mo_414431.main := by
  intro k _ _ a b c ha hb hc hab hsum
  exact Polynomial.abc ha hb hc hab hsum
