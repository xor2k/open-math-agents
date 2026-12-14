import OMAStatements.S_mo_437858

theorem OMA.solution : type_of% @OMA.S_mo_437858.main :=
  fun a p ha => ⟨p.summable_iff.mpr ha, p.tsum_eq a⟩
