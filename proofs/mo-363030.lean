import OMAStatements.S_mo_363030

open OMA.S_mo_363030

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x _ hx₀ hx₁
  have hsign : |(if m < 0 then 1 else (-1 : ℝ) ^ m.natAbs)| = 1 := by
    split_ifs <;> simp [abs_pow]
  have hfactor :
      0 ≤ normFactor n m.natAbs * Real.sqrt ((1 - x ^ 2) ^ m.natAbs) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simp only [L, abs_mul, hsign, one_mul, abs_of_nonneg hfactor]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hfactor
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : 0 ≤ c n m.natAbs j := by
    unfold c
    positivity
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hc, abs_of_nonneg (pow_nonneg hx₀ _)]
  exact mul_le_of_le_one_right hc (pow_le_one₀ hx₀ hx₁)
