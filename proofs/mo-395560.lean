import OMAStatements.S_mo_395560

theorem OMA.solution : type_of% @OMA.S_mo_395560.main := by
  rintro ⟨nabla, leibniz⟩
  have h : (0 : ℚ) = 1 := by
    simpa [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one] using
      leibniz Polynomial.X 1
  exact zero_ne_one h
