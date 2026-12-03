import OMAStatements.S_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2), Polynomial.C (1 / 4) * Polynomial.X, ?_⟩
    have h1 : (2 : Polynomial ℚ) = Polynomial.C 2 := rfl
    rw [show Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - 2) +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (2 * Polynomial.X) =
        (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 4 : ℚ) * 2) * Polynomial.X ^ 2 -
          Polynomial.C (-1 / 2 : ℚ) * 2 by ring,
      h1, ← map_mul, ← map_add, ← map_mul]
    norm_num
  · ring
  · intro h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
    have hcoeff : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_X] at hcoeff
  · intro h
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h
    have hcoeff : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_X] at hcoeff
