import OMAStatements.S_oeis_a254835

open OMA.S_oeis_a254835 (nonagons)

/-- At index 23 the recurrence predicts 189, whereas the sequence has value 187. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835.main) := by
  intro h
  have counterexample :
      nonagons 23 ≠ 2 * nonagons 22 - 2 * nonagons 21 +
        2 * nonagons 20 - nonagons 19 := by decide
  exact counterexample (h.1 23 (by decide))
