import OMAStatements.S_mo_412635

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  constructor
  · intro x y
    refine ⟨fun t => x + t * (y - x), by ring, by ring, fun t => ?_⟩
    simpa using ((hasDerivAt_id t).mul_const (y - x)).const_add x
  · intro ρ hρ x
    exact is_const_of_deriv_eq_zero (fun t => (hρ x t).differentiableAt) (fun t => (hρ x t).deriv) 1 0
