import OMAStatements.S_mo_199789

open OMA.S_mo_199789 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_199789.main := by
  intro n hn
  have hne : firstPontryagin n ≠ 0 := by
    intro h
    have e := congrArg (eval (fun _ : Fin n => (1 : ℝ))) h
    simp [firstPontryagin] at e
    exact (Nat.ne_of_gt hn) e
  have hz : eval (fun _ : Fin n => (0 : ℝ)) (firstPontryagin n) = 0 := by
    simp [firstPontryagin]
  have hi : isHyperoctahedralInvariant n (firstPontryagin n) := by
    constructor
    · intro σ
      simp only [firstPontryagin, map_sum, map_pow, rename_X]
      exact Equiv.sum_comp σ (fun i => (X i : MvPolynomial (Fin n) ℝ) ^ 2)
    · intro ε hε
      simp only [firstPontryagin, map_sum, map_pow, aeval_X, mul_pow]
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_pow, hε, map_one, one_mul]
  refine ⟨hne, hz, hi, ?_⟩
  intro S hS hinj
  apply hne
  apply hinj
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (hS _ hi hz))
