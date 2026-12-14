import OMAStatements.S_mo_109521

theorem OMA.solution : type_of% @OMA.S_mo_109521.main := by
  intro m hm
  exact (liouville_liouvilleNumber (by exact_mod_cast hm)).transcendental
