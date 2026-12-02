import OMAStatements.S_mo_421132

-- adapted from `OAI.Tingley.extension_norm_eq` in proofs/mo-387291.lean
theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  intro E _ _ p f
  exact exists_extension_norm_eq p f
