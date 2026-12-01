import OMAStatements.S_mo_336539

open CategoryTheory CategoryTheory.Limits

/-- A pullback-preserving functor preserves each of the consecutive-edge Segal squares. -/
theorem OMA.solution : type_of% @OMA.S_mo_336539.main := by
  intro C D _ _ F _ X hX n
  exact F.map_isPullback (hX n)
