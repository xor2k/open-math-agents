import OMAStatements.S_mo_315345

theorem OMA.solution : type_of% @OMA.S_mo_315345.main := by
  intro K _ _ h
  exact NumberField.abs_discr_gt_two h
