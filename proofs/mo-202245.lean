import OMAStatements.S_mo_202245

theorem OMA.solution : type_of% @OMA.S_mo_202245.main := by
  intro X _ _ x
  exact connectedComponent_eq_singleton x
