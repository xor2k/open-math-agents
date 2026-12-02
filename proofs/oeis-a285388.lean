import OMAStatements.S_oeis_a285388
import Mathlib

namespace OMA.A285388Help

theorem sum_formula (N : ℕ) :
    Finset.sum (Finset.range N) (fun k => (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k)
      = 2 * N * (Nat.centralBinom N : ℚ) / 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.succ_mul_centralBinom_succ N
    have h' : ((N : ℚ) + 1) * (Nat.centralBinom (N + 1) : ℚ) = 2 * (2 * N + 1) * (Nat.centralBinom N : ℚ) := by
      exact_mod_cast h
    have h4 : (4 : ℚ) ^ (N + 1) = 4 * 4 ^ N := by ring
    rw [h4]
    field_simp
    push_cast
    nlinarith [h']

end OMA.A285388Help

theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  have hn' : (n : ℚ) ≠ 0 := by positivity
  unfold OMA.S_oeis_a285388.sumA
  rw [OMA.A285388Help.sum_formula, Nat.centralBinom_eq_two_mul_choose]
  have e : (2 : ℕ) * n ^ 2 - 1 + 1 = 2 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  have h4 : (4 : ℚ) ^ (n ^ 2) = 2 * 2 ^ (2 * n ^ 2 - 1) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', e, mul_comm]
  rw [h4]
  push_cast
  field_simp
