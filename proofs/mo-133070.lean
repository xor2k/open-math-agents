import OMAStatements.S_mo_133070

/-- A global change of variables would send the equilibrium at zero to a zero of `F`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133070.main) := by
  intro h
  obtain ⟨a, f, g, _, _, _, _, hEq⟩ :=
    h (fun _ : ℝ => (1 : ℝ)) contDiff_const
  exact one_ne_zero (show (1 : ℝ) = 0 by simpa only [mul_zero] using hEq 0)
