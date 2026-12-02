import OMAStatements.S_mo_344378

-- adapted from `OMA.solution` in proofs/mo-301011.lean
/-- Every natural number is a sum of four squares. -/
theorem OMA.solution : type_of% @OMA.S_mo_344378.main :=
  Nat.sum_four_squares
