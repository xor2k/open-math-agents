import OMAStatements.S_oeis_a230059

open OMA.S_oeis_a230059
open PowerSeries

namespace OMA.A230059Proof

lemma a_add_six (n : ℕ) (hn : 2 ≤ n) :
    a (n + 6) = a n + (n : ℤ) + 2 := by
  have hn₁ : ¬ n ≤ 1 := by omega
  have hn₂ : ¬ n + 6 ≤ 1 := by omega
  simp only [a, if_neg hn₁, if_neg hn₂, Nat.cast_add, Nat.cast_ofNat]
  have h : ((n : ℤ) + 6 - 1) ^ 2 - 1 =
      ((n : ℤ) - 1) ^ 2 - 1 + ((n : ℤ) + 2) * 12 := by
    ring
  rw [h, Int.add_mul_ediv_right _ _ (by decide : (12 : ℤ) ≠ 0)]
  ring

lemma shifted_a (n k : ℕ) (hk : 2 ≤ k) :
    a (n + 6 + k) = a (n + k) + ((n + k : ℕ) : ℤ) + 2 := by
  rw [show n + 6 + k = n + k + 6 by omega, a_add_six (n + k) (by omega)]

lemma zero_of_six_period {f : ℕ → ℤ}
    (hbase : ∀ n : ℕ, n < 6 → f n = 0)
    (hperiod : ∀ n : ℕ, f (n + 6) = f n) (n : ℕ) : f n = 0 := by
  refine Nat.stepInduction (motive := fun k => f k = 0) 6 hbase ?_ n
  intro k ih
  rw [hperiod k]
  simpa only [Nat.add_zero] using ih 0 (by decide)

def generatingDifference (n : ℕ) : ℤ :=
  a (n + 8) - a (n + 7) - a (n + 6) + a (n + 4) + a (n + 3) - a (n + 2)

lemma generatingDifference_zero (n : ℕ) : generatingDifference n = 0 := by
  refine zero_of_six_period (f := generatingDifference) ?_ ?_ n
  · intro k hk
    interval_cases k <;> decide
  · intro k
    simp only [generatingDifference]
    linear_combination (norm := skip)
      shifted_a k 8 (by decide) - shifted_a k 7 (by decide) - shifted_a k 6 (by decide) +
        shifted_a k 4 (by decide) + shifted_a k 3 (by decide) - shifted_a k 2 (by decide)
    simp only [Nat.cast_add, Nat.cast_ofNat] <;> ring

def recurrenceDifference (n : ℕ) : ℤ :=
  2 * a (n + 5) + 2 * a (n + 2) + 4 * a (n + 3) + 4 * a (n + 4) -
    ((n + 5 : ℕ) : ℤ) ^ 2 + 5 * ((n + 5 : ℕ) : ℤ) - 2

lemma recurrenceDifference_zero (n : ℕ) : recurrenceDifference n = 0 := by
  refine zero_of_six_period (f := recurrenceDifference) ?_ ?_ n
  · intro k hk
    interval_cases k <;> decide
  · intro k
    simp only [recurrenceDifference]
    linear_combination (norm := skip)
      2 * shifted_a k 5 (by decide) + 2 * shifted_a k 2 (by decide) +
        4 * shifted_a k 3 (by decide) + 4 * shifted_a k 4 (by decide)
    simp only [Nat.cast_add, Nat.cast_ofNat] <;> ring

end OMA.A230059Proof

open OMA.A230059Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  constructor
  · have hleft :
        PowerSeries.mk a * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
          PowerSeries.mk a - PowerSeries.mk a * X ^ 1 - PowerSeries.mk a * X ^ 2 +
            PowerSeries.mk a * X ^ 4 + PowerSeries.mk a * X ^ 5 -
              PowerSeries.mk a * X ^ 6 := by
      ring
    have hright : (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) =
        X ^ 5 + X ^ 6 - X ^ 7 := by
      ring
    rw [hleft, hright]
    apply PowerSeries.ext
    intro n
    simp only [map_add, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow]
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · have h₁ : 1 ≤ n := by omega
      have h₂ : 2 ≤ n := by omega
      have h₄ : 4 ≤ n := by omega
      have h₅ : 5 ≤ n := by omega
      have h₆ : 6 ≤ n := by omega
      have ne₅ : n ≠ 5 := by omega
      have ne₆ : n ≠ 6 := by omega
      have ne₇ : n ≠ 7 := by omega
      simp only [if_pos h₁, if_pos h₂, if_pos h₄, if_pos h₅, if_pos h₆,
        if_neg ne₅, if_neg ne₆, if_neg ne₇, add_zero, sub_zero]
      have h := generatingDifference_zero (n - 8)
      unfold generatingDifference at h
      rw [show n - 8 + 8 = n by omega,
        show n - 8 + 7 = n - 1 by omega,
        show n - 8 + 6 = n - 2 by omega,
        show n - 8 + 4 = n - 4 by omega,
        show n - 8 + 3 = n - 5 by omega,
        show n - 8 + 2 = n - 6 by omega] at h
      exact h
  · intro n hn
    have h := recurrenceDifference_zero (n - 5)
    unfold recurrenceDifference at h
    rw [show n - 5 + 5 = n by omega,
      show n - 5 + 2 = n - 3 by omega,
      show n - 5 + 3 = n - 2 by omega,
      show n - 5 + 4 = n - 1 by omega] at h
    try push_cast
    linear_combination h
