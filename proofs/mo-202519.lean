import OMAStatements.S_mo_202519

theorem OMA.solution : type_of% @OMA.S_mo_202519.main := by
  intro X Y _ _ f hContinuous hOpen S
  rw [frontier, frontier, Set.preimage_sdiff,
    hOpen.preimage_closure_eq_closure_preimage hContinuous S,
    hOpen.preimage_interior_eq_interior_preimage hContinuous S]
