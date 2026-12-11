import OMAStatements.S_mo_348295

theorem OMA.solution : type_of% @OMA.S_mo_348295.main := by
  intro s hs
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  have hterm := LSeries.term_def₀
    (f := fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (by simp) s
  simpa only [LSeries, hterm, Complex.cpow_neg, div_eq_mul_inv] using h
