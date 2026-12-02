import OMAStatements.S_mo_475058

open OMA.S_mo_475058 Polynomial

private def counterexample : BinaryQuadratic := ⟨0, 0, -1, -1, 0, 0⟩

private theorem counterexample_eval (x y : ℤ) : counterexample.eval x y = -x - y ^ 2 := by
  simp [counterexample, BinaryQuadratic.eval, sub_eq_add_neg, add_comm]

private theorem counterexample_irreducible : Irreducible counterexample.polynomial := by
  let r : Polynomial ℚ := -((X : Polynomial ℚ) ^ 2)
  have h : counterexample.polynomial = -(X - C r) := by
    simp only [counterexample, BinaryQuadratic.polynomial, r, Int.cast_zero, Int.cast_neg,
      Int.cast_one, C_0, C_1, C_neg, zero_mul, zero_add, neg_one_mul,
      sub_eq_add_neg, neg_neg, neg_add_rev, add_comm]
    exact congrArg (fun p : Polynomial (Polynomial ℚ) => p + -C ((X : Polynomial ℚ) ^ 2))
      (neg_one_mul X)
  rw [h]
  exact Associated.irreducible ⟨-1, mul_neg_one _⟩ (irreducible_X_sub_C r)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_475058.main) := by
  intro claim
  have hcase : counterexample.iwaniecCaseOne := by
    refine ⟨?_, ?_, counterexample_irreducible, ?_, ?_, Or.inr ⟨0, ?_⟩⟩
    · norm_num [counterexample, BinaryQuadratic.degreeTwo]
    · intro d _ _ hc _ _ _
      exact Nat.dvd_one.mp (by simpa [counterexample] using hc)
    · intro bound
      refine ⟨-(2 * (bound : ℤ) + 1), 0, ?_, ?_⟩
      · simp [counterexample_eval]
        omega
      · refine ⟨(bound : ℤ), ?_⟩
        rw [counterexample_eval]
        ring
    · intro u v _ hv hu
      norm_num [counterexample] at hv hu
      exact ⟨by linarith, by linarith⟩
    · norm_num [counterexample, BinaryQuadratic.smallDiscriminant]
  obtain ⟨p, _, _, x, y, hx, _, heval⟩ := claim counterexample hcase 0
  rw [counterexample_eval] at heval
  linarith [sq_nonneg y, Int.natCast_nonneg p]
