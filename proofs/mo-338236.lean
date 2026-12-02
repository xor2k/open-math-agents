import OMAStatements.S_mo_338236
import Mathlib

namespace H338236
lemma inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma nth_le (j : ℕ) : Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ j ih =>
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime j)
      (Nat.prime_nth_prime j).ne_zero
    have : Nat.nth Nat.Prime (j+1) ≤ p := by
      by_contra h
      have := Nat.le_nth_of_lt_nth_succ (not_le.mp h) hp
      omega
    rw [pow_succ]; omega

lemma ns : ¬ Summable (fun j : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ)) := by
  intro h
  apply not_summable_one_div_on_primes
  have hi := Nat.nth_injective inf
  rw [← hi.summable_iff]
  · convert h using 1
    ext j
    simp [Set.indicator, Nat.prime_nth_prime j]
  · intro x hx
    have : ¬ x.Prime := by
      intro hp
      exact hx (Nat.range_nth_of_infinite inf ▸ hp)
    simp [Set.indicator, this]

lemma term (j : ℕ) : (1 : ℝ) / (Nat.nth Nat.Prime j : ℝ) ≤
    ((j:ℝ) + 2) * ((Nat.nth Nat.Prime j : ℝ) ^ (-((j:ℝ) + 2) / ((j:ℝ) + 1))) := by
  set x : ℝ := (Nat.nth Nat.Prime j : ℝ)
  have hx : (2:ℝ) ≤ x := by
    have := (Nat.prime_nth_prime j).two_le
    simp only [x]; exact_mod_cast this
  have hx0 : 0 < x := by linarith
  have hxle : x ≤ (2:ℝ) ^ (j+1) := by simp only [x]; exact_mod_cast nth_le j
  have hsplit : x ^ (-((j:ℝ) + 2) / ((j:ℝ) + 1)) = x⁻¹ * (x ^ ((1:ℝ)/((j:ℝ)+1)))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
    congr 1
    field_simp
    ring
  have hroot : x ^ ((1:ℝ)/((j:ℝ)+1)) ≤ 2 := by
    calc x ^ ((1:ℝ)/((j:ℝ)+1)) ≤ ((2:ℝ) ^ (j+1)) ^ ((1:ℝ)/((j:ℝ)+1)) :=
          Real.rpow_le_rpow hx0.le hxle (by positivity)
      _ = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have hr0 : 0 < x ^ ((1:ℝ)/((j:ℝ)+1)) := by positivity
  rw [hsplit]
  rw [one_div, ← mul_assoc, mul_comm _ x⁻¹, mul_assoc]
  have : 1 ≤ ((j:ℝ) + 2) * (x ^ ((1:ℝ)/((j:ℝ)+1)))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hr0]
    have : (0:ℝ) ≤ j := by positivity
    linarith
  have hxi : 0 < x⁻¹ := by positivity
  nlinarith
end H338236

open H338236 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338236.main) := by
  rintro ⟨-, h⟩
  apply ns
  have h2 := h.abs
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h2
  refine (term j).trans (le_of_eq ?_)
  show _ = |(-1:ℝ)^(j+2) * ((j+2:ℕ):ℝ) * ((Nat.nth Nat.Prime (j+2-1-1) : ℕ):ℝ) ^ (-((j+2:ℕ):ℝ)/((j+2-1:ℕ):ℝ))|
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have e : ((j + 2 - 1 : ℕ) : ℝ) = (j:ℝ) + 1 := by
    rw [show j + 2 - 1 = j + 1 by omega]; push_cast; ring
  simp only [e, show j + 2 - 1 - 1 = j by omega]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  push_cast; ring_nf
