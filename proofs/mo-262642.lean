import OMAStatements.S_mo_262642

theorem OMA.solution : type_of% @OMA.S_mo_262642.main := by
  intro Obj Arr dom _ identity hdom _ A B
  constructor
  · exact congrArg identity
  · intro h
    calc
      A = dom (identity A) := (hdom A).symm
      _ = dom (identity B) := congrArg dom h
      _ = B := hdom B
