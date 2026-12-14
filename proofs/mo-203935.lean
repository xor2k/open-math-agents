import OMAStatements.S_mo_203935

theorem OMA.solution : type_of% @OMA.S_mo_203935.main := by
  intro Ω m μ hμ X hint hindep hident
  simpa only [div_eq_inv_mul] using
    ProbabilityTheory.strong_law_ae_real X hint hindep hident
