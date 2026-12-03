import OMAStatements.S_mo_236278

theorem OMA.solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  have h1 : C < (n : ℝ) * t := (div_lt_iff₀ ht).mp hn
  have h2 : (n : ℝ) * t < ((n : ℝ) + 1) * t + 1 := by nlinarith
  have h3 : ((n : ℝ) + 1) * t + 1 ≤ Real.exp (((n : ℝ) + 1) * t) :=
    Real.add_one_le_exp (((n : ℝ) + 1) * t)
  linarith
