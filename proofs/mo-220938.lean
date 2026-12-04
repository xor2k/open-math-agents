import OMAStatements.S_mo_220938

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  simpa only [Nat.cast_mul, Nat.centralBinom_eq_two_mul_choose] using
    congrArg (fun m : ℕ => (m : ℚ)) (succ_mul_catalan_eq_centralBinom n)
