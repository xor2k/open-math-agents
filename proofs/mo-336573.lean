import OMAStatements.S_mo_336573

open Polynomial OMA.S_mo_336573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336573.main) := by
  intro identity
  obtain ⟨a, b, congruence⟩ := identity 1 1 (by decide) (by decide) 1
  have top : topQuotient 1 1 = k + h := by
    norm_num [topQuotient, Finset.sum_range_succ, Nat.choose_succ_succ]
    ring
  have eq : h = h ^ 2 * a + k ^ 2 * b := by
    simpa [top, add_sub_cancel_left] using congruence
  -- Set the fiber variable to zero and compare the linear coefficients.
  have specialized : (X : ℤ[X]) = X ^ 2 * constantCoeff a := by
    simpa only [map_add, map_mul, map_pow, h, k, constantCoeff_apply, coeff_C_zero,
      coeff_X_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero] using
      congrArg (constantCoeff : R →+* ℤ[X]) eq
  simpa [coeff_X_pow_mul'] using congrArg (fun p : ℤ[X] => p.coeff 1) specialized
