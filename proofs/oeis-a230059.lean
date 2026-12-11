import OMAStatements.S_oeis_a230059

namespace A230059Proof

open OMA.S_oeis_a230059 (a)

private theorem a_add_six (n : ℕ) (hn : 2 ≤ n) :
    a (n + 6) = a n + (n : ℤ) + 2 := by
  rw [a, a, if_neg (by omega), if_neg (by omega)]
  push_cast
  rw [show ((n : ℤ) + 6 - 1) ^ 2 - 1 =
    ((n : ℤ) + 2) * 12 + (((n : ℤ) - 1) ^ 2 - 1) by ring,
    Int.mul_add_ediv_right _ _ (by decide : (12 : ℤ) ≠ 0)]
  ring

private theorem periodic_zero (f : ℕ → ℤ)
    (step : ∀ n, f (n + 6) = f n) (base : ∀ n < 6, f n = 0) (n : ℕ) :
    f n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · exact base n hn
    · rw [show n = n - 6 + 6 by omega, step]
      exact ih (n - 6) (by omega)

private theorem gen_tail (n : ℕ) :
    a (n + 8) - a (n + 7) - a (n + 6) + a (n + 4) + a (n + 3) - a (n + 2) = 0 := by
  refine periodic_zero (fun k =>
    a (k + 8) - a (k + 7) - a (k + 6) + a (k + 4) + a (k + 3) - a (k + 2)) ?_ ?_ n
  · intro k
    simp only [add_right_comm k 6, a_add_six (k + 8) (by omega),
      a_add_six (k + 7) (by omega), a_add_six (k + 6) (by omega),
      a_add_six (k + 4) (by omega), a_add_six (k + 3) (by omega),
      a_add_six (k + 2) (by omega)]
    push_cast
    ring
  · intro k hk
    interval_cases k <;> decide

private theorem rec_tail (n : ℕ) :
    2 * a (n + 5) + 2 * a (n + 2) + 4 * a (n + 3) + 4 * a (n + 4) -
      ((n : ℤ) + 5) ^ 2 + 5 * ((n : ℤ) + 5) - 2 = 0 := by
  refine periodic_zero (fun k =>
    2 * a (k + 5) + 2 * a (k + 2) + 4 * a (k + 3) + 4 * a (k + 4) -
      ((k : ℤ) + 5) ^ 2 + 5 * ((k : ℤ) + 5) - 2) ?_ ?_ n
  · intro k
    simp only [add_right_comm k 6, a_add_six (k + 5) (by omega),
      a_add_six (k + 2) (by omega), a_add_six (k + 3) (by omega),
      a_add_six (k + 4) (by omega)]
    push_cast
    ring
  · intro k hk
    interval_cases k <;> decide

end A230059Proof

open OMA.S_oeis_a230059 (a)
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  constructor
  · have hd : ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : PowerSeries ℤ) =
        1 - X ^ 1 - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by ring
    have hr : (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) =
        X ^ 5 + X ^ 6 - X ^ 7 := by ring
    rw [hd, hr]
    apply PowerSeries.ext
    intro n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub,
      coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases hn : n < 8
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 8 := ⟨n - 8, by omega⟩
      simp only [if_pos (show 1 ≤ k + 8 by omega), if_pos (show 2 ≤ k + 8 by omega),
        if_pos (show 4 ≤ k + 8 by omega), if_pos (show 5 ≤ k + 8 by omega),
        if_pos (show 6 ≤ k + 8 by omega),
        if_neg (show k + 8 ≠ 5 by omega), if_neg (show k + 8 ≠ 6 by omega),
        if_neg (show k + 8 ≠ 7 by omega), add_zero, sub_zero,
        show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
        show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega,
        show k + 8 - 6 = k + 2 by omega]
      exact A230059Proof.gen_tail k
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
    rw [show k + 5 - 3 = k + 2 by omega, show k + 5 - 2 = k + 3 by omega,
      show k + 5 - 1 = k + 4 by omega]
    push_cast
    linarith only [A230059Proof.rec_tail k]
