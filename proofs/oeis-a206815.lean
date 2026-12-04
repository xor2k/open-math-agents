import OMAStatements.S_oeis_a206815
open OMA.S_oeis_a206815

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206815.main) := by
  intro h
  have hb := (h 20 (by decide)).2
  have hbad : binomialSolutions 20 ∉ ({1, 2, 3} : Finset ℕ) := by
    decide
  exact hbad hb
