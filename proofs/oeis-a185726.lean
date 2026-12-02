import OMAStatements.S_oeis_a185726

open Polynomial OMA.S_oeis_a185726
open scoped Polynomial BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hF, hD, hS⟩
  -- The two power series identities make the denominator a divisor of the product.
  have hmul : annihilator * numerator = D * S := by
    apply Polynomial.coe_injective ℚ
    simp only [Polynomial.coe_mul]
    rw [← hD, ← hS]
    ac_rfl
  have hne : annihilator * numerator ≠ 0 := by
    intro h
    have h₀ := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num [annihilator, numerator] at h₀
  have hA : annihilator.natDegree ≤ 4 := by
    unfold annihilator
    have hbase : (1 - X : ℚ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    simpa using natDegree_pow_le_of_le 4 hbase
  have hN : numerator.natDegree ≤ 4 := by
    unfold numerator
    exact (natDegree_sub_le _ _).trans (by simp [natDegree_pow])
  have hdeg : D.natDegree ≤ 8 :=
    (natDegree_le_of_dvd ⟨S, hmul⟩ hne).trans (natDegree_mul_le.trans (Nat.add_le_add hA hN))
  have hzero : D.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)

  -- The first ten coefficients of the numerator identity determine D through degree nine.
  have hcoeff (n : ℕ) (hn : n < 10) :
      ∑ i ∈ Finset.range n.succ, D.coeff i * rowData (n - i) = numerator.coeff n := by
    have h := congrArg (PowerSeries.coeff n) hD
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_coe] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_coe, hF _ (by omega)]
  have h0 := hcoeff 0 (by decide)
  have h1 := hcoeff 1 (by decide)
  have h2 := hcoeff 2 (by decide)
  have h3 := hcoeff 3 (by decide)
  have h4 := hcoeff 4 (by decide)
  have h5 := hcoeff 5 (by decide)
  have h6 := hcoeff 6 (by decide)
  have h7 := hcoeff 7 (by decide)
  have h8 := hcoeff 8 (by decide)
  have h9 := hcoeff 9 (by decide)
  norm_num [Finset.sum_range_succ, rowData, numerator, coeff_one, coeff_X_pow]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hnine : D.coeff 9 = 20 := by
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  norm_num [hzero] at hnine
