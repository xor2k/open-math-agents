import OMAStatements.S_mo_271067

theorem OMA.solution : type_of% @OMA.S_mo_271067.main :=
  fun _ σ τ => Equiv.Perm.isConj_iff_cycleType_eq
