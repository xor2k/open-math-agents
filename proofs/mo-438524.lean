import OMAStatements.S_mo_438524

theorem OMA.solution : type_of% @OMA.S_mo_438524.main := by
  intro p hp
  let : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  exact IsCyclic.exists_generator (α := (ZMod p)ˣ)
