import OMAStatements.S_arxiv_1801_01878

open PowerSeries
open scoped BigOperators

private theorem fourthRootAverage (d : ℤ) :
    (∑ k ∈ Finset.range 4, (Complex.I ^ d) ^ k) / 4 =
      if d % 4 = 0 then 1 else 0 := by
  have hperiod : Complex.I ^ d = Complex.I ^ (d % 4) := by
    calc
      Complex.I ^ d = Complex.I ^ (d % 4 + 4 * (d / 4)) := by
        rw [Int.emod_add_mul_ediv]
      _ = Complex.I ^ (d % 4) := by
        rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
        simp
  rw [hperiod]
  have h₀ : 0 ≤ d % 4 := Int.emod_nonneg _ (by decide)
  have h₄ : d % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases d % 4 <;>
    norm_num [Finset.sum_range_succ, zpow_ofNat, pow_succ, Complex.I_mul_I]

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, map_sum]
  simp only [coeff_C_mul, coeff_rescale, ← map_pow, ← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum]
  have hterm (k : ℕ) :
      (Complex.I ^ (-α * (k : ℤ)) / 4) * (Complex.I ^ k) ^ n =
        (Complex.I ^ ((n : ℤ) - α)) ^ k / 4 := by
    rw [div_mul_eq_mul_div, ← pow_mul, ← zpow_natCast, Int.natCast_mul,
      ← zpow_add₀ Complex.I_ne_zero, mul_comm (k : ℤ) (n : ℤ), ← add_mul,
      neg_add_eq_sub, zpow_mul, zpow_natCast]
  simp_rw [hterm]
  rw [← Finset.sum_div, fourthRootAverage]
  have hcongr : ((n : ℤ) - α) % 4 = 0 ↔ (n : ℤ) ≡ α [ZMOD 4] :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.symm
  by_cases h : (n : ℤ) ≡ α [ZMOD 4] <;> simp [hcongr, h]
