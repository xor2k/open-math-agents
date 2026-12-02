import OMAStatements.S_mo_296077

theorem OMA.solution : type_of% @OMA.S_mo_296077.main := by
  intro R M _ _ _ _ _ _ I hI
  exact I.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) hI
