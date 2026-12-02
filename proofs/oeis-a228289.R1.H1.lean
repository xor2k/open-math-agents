import OMAReductions.R_oeis_a228289_R1
import Mathlib

/-!
# Sun's finite Domb number identity

The identity is Lemma 3.1 of Zhi-Hong Sun's *Congruences for Domb and
Almkvist–Zudilin numbers* (arXiv:1302.1715). The two sums satisfy the same
Domb recurrence by creative telescoping.
Factorial expressions extended by zero allow the telescoping equations to
hold at the ends of the summation ranges.
-/

namespace OMA.A228289H1

open Finset
open OMA.S_oeis_a228289

private def fac (n : ℕ) : ℚ := n.factorial

private theorem fac_ne (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact_mod_cast Nat.factorial_ne_zero n

private theorem fac_succ (n : ℕ) : fac (n + 1) = ((n : ℚ) + 1) * fac n := by
  simp [fac, Nat.factorial_succ]

private theorem fac_double_succ (n : ℕ) :
    fac (2 * (n + 1)) = (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * fac (2 * n) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, fac_succ, fac_succ]
  push_cast
  ring

private theorem choose_fac {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℚ) = fac n / (fac k * fac (n - k)) := by
  rw [eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _)), ← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private def invFac (z : ℤ) : ℚ :=
  if 0 ≤ z then (fac z.toNat)⁻¹ else 0

private theorem invFac_nat (n : ℕ) : invFac (n : ℤ) = (fac n)⁻¹ := by
  simp [invFac]

private theorem invFac_step (z : ℤ) :
    ((z : ℚ) + 1) * invFac (z + 1) = invFac z := by
  by_cases h : 0 ≤ z
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg h⟩
    rw [← Int.natCast_succ, invFac_nat, invFac_nat, fac_succ]
    push_cast
    field_simp [fac_ne]
  · have hz : z = -1 ∨ z + 1 < 0 := by omega
    rcases hz with rfl | hz
    · norm_num [invFac]
    · simp [invFac, h, show ¬ 0 ≤ z + 1 by omega]

private def central (z : ℤ) : ℚ :=
  if 0 ≤ z then fac (2 * z.toNat) / fac z.toNat ^ 4 else 0

private theorem central_nat (n : ℕ) :
    central (n : ℤ) = fac (2 * n) / fac n ^ 4 := by
  simp [central]

private theorem central_step (z : ℤ) :
    (2 * (z : ℚ) + 1) * central z = ((z : ℚ) + 1) ^ 3 / 2 * central (z + 1) := by
  by_cases h : 0 ≤ z
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = z := ⟨z.toNat, Int.toNat_of_nonneg h⟩
    rw [← Int.natCast_succ, central_nat, central_nat, fac_double_succ, fac_succ]
    push_cast
    field_simp [fac_ne]
  · have hz : z = -1 ∨ z + 1 < 0 := by omega
    rcases hz with rfl | hz
    · norm_num [central]
    · simp [central, h, show ¬ 0 ≤ z + 1 by omega]

private def leftTerm (n k : ℕ) : ℚ :=
  fac n ^ 2 * central (k : ℤ) * central ((n : ℤ) - k)

private theorem leftTerm_zero {n k : ℕ} (h : n < k) : leftTerm n k = 0 := by
  rw [leftTerm, show central ((n : ℤ) - k) = 0 by
    simp only [central, if_neg (show ¬ 0 ≤ (n : ℤ) - k by omega)], mul_zero]

private theorem leftTerm_choose {n k : ℕ} (h : k ≤ n) :
    leftTerm n k =
      (n.choose k : ℚ) ^ 2 * ((2 * n - 2 * k).choose (n - k) : ℚ) * ((2 * k).choose k : ℚ) := by
  have hd : (2 * n - 2 * k) = 2 * (n - k) := by omega
  rw [leftTerm, ← Int.ofNat_sub h, central_nat, central_nat, hd,
    choose_fac h, choose_fac (by omega : n - k ≤ 2 * (n - k)),
    choose_fac (by omega : k ≤ 2 * k)]
  rw [show 2 * (n - k) - (n - k) = n - k by omega, show 2 * k - k = k by omega]
  field_simp [fac_ne]

private def weight (k : ℕ) : ℚ :=
  fac (2 * k) / fac k ^ 5 / 16 ^ k

private theorem weight_step (k : ℕ) :
    weight (k + 1) = (2 * (k : ℚ) + 1) / (8 * ((k : ℚ) + 1) ^ 4) * weight k := by
  simp only [weight, fac_double_succ, fac_succ, pow_succ (16 : ℚ)]
  field_simp [fac_ne]
  ring

private def rightTerm (n k : ℕ) : ℚ :=
  (4 : ℚ) ^ n * weight k * fac (n + k) * invFac ((n : ℤ) - 2 * k)

private theorem rightTerm_zero {n k : ℕ} (h : n < 2 * k) : rightTerm n k = 0 := by
  rw [rightTerm, show invFac ((n : ℤ) - 2 * k) = 0 by
    simp only [invFac, if_neg (show ¬ 0 ≤ (n : ℤ) - 2 * k by omega)], mul_zero]

private theorem rightTerm_choose {n k : ℕ} (h : 2 * k ≤ n) :
    rightTerm n k = (4 : ℚ) ^ (n - 2 * k) *
      (((2 * k).choose k : ℚ) ^ 2 * ((3 * k).choose k : ℚ)) * ((n + k).choose (3 * k) : ℚ) := by
  rw [rightTerm, show (n : ℤ) - 2 * k = ((n - 2 * k : ℕ) : ℤ) by omega,
    invFac_nat, weight,
    choose_fac (by omega : k ≤ 2 * k), choose_fac (by omega : k ≤ 3 * k),
    choose_fac (by omega : 3 * k ≤ n + k)]
  rw [show 2 * k - k = k by omega, show 3 * k - k = 2 * k by omega,
    show n + k - 3 * k = n - 2 * k by omega]
  have hp : (4 : ℚ) ^ n = 4 ^ (n - 2 * k) * 16 ^ k := by
    conv_lhs => rw [show n = n - 2 * k + 2 * k by omega, pow_add, pow_mul]
    norm_num
  rw [hp]
  field_simp [fac_ne]

private theorem odd_sub_ne (z : ℤ) : 2 * (z : ℚ) - 1 ≠ 0 := by
  have h : 2 * z - 1 ≠ 0 := by omega
  exact_mod_cast h

private theorem central_prev (z : ℤ) :
    central (z - 1) = ((z : ℚ) ^ 3 / (2 * (2 * (z : ℚ) - 1))) * central z := by
  have h := central_step (z - 1)
  rw [sub_add_cancel] at h
  push_cast at h
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num) (odd_sub_ne z))]
  linear_combination 2 * h

private theorem central_next (k : ℕ) :
    central ((k + 1 : ℕ) : ℤ) =
      (2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) ^ 3) * central (k : ℤ) := by
  have h := central_step (k : ℤ)
  push_cast at h
  rw [Int.natCast_succ]
  field_simp
  linear_combination -2 * h

private theorem left_prev (n k : ℕ) :
    leftTerm n k =
      (((n : ℚ) + 1 - k) ^ 3 / (2 * ((n : ℚ) + 1) ^ 2 * (2 * ((n : ℚ) + 1 - k) - 1)))
        * leftTerm (n + 1) k := by
  have h : (n : ℤ) - k = (((n + 1 : ℕ) : ℤ) - k) - 1 := by omega
  have hn := odd_sub_ne (((n + 1 : ℕ) : ℤ) - k)
  push_cast at hn
  rw [leftTerm, h, central_prev, leftTerm, fac_succ]
  push_cast
  field_simp [hn]

private theorem left_shift (n k : ℕ) :
    leftTerm n (k + 1) =
      ((2 * (k : ℚ) + 1) * ((n : ℚ) - k) ^ 3 /
        (((k : ℚ) + 1) ^ 3 * (2 * ((n : ℚ) - k) - 1))) * leftTerm n k := by
  have h : (n : ℤ) - ((k + 1 : ℕ) : ℤ) = ((n : ℤ) - k) - 1 := by omega
  have hn := odd_sub_ne ((n : ℤ) - k)
  push_cast at hn
  rw [leftTerm, central_next, h, central_prev, leftTerm]
  push_cast
  field_simp [hn]

private theorem invFac_prev (z : ℤ) : invFac (z - 1) = (z : ℚ) * invFac z := by
  simpa using (invFac_step (z - 1)).symm

private theorem right_prev (n k : ℕ) :
    rightTerm n k = (((n : ℚ) + 1 - 2 * k) / (4 * ((n : ℚ) + 1 + k))) * rightTerm (n + 1) k := by
  have h : (n : ℤ) - 2 * k = (((n + 1 : ℕ) : ℤ) - 2 * k) - 1 := by omega
  rw [rightTerm, h, invFac_prev, rightTerm, pow_succ,
    show n + 1 + k = (n + k) + 1 by omega, fac_succ]
  push_cast
  have hn : (n : ℚ) + 1 + k ≠ 0 := by positivity
  field_simp [hn]
  ring

private theorem right_shift (n k : ℕ) :
    rightTerm n (k + 1) =
      ((2 * (k : ℚ) + 1) * ((n : ℚ) + k + 1) * ((n : ℚ) - 2 * k) * ((n : ℚ) - 2 * k - 1) /
        (8 * ((k : ℚ) + 1) ^ 4)) * rightTerm n k := by
  have h : (n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) = ((n : ℤ) - 2 * k) - 1 - 1 := by omega
  rw [rightTerm, h, invFac_prev, invFac_prev, weight_step,
    show n + (k + 1) = (n + k) + 1 by omega, fac_succ, rightTerm]
  push_cast
  field_simp

private def midCoeff (n : ℚ) : ℚ := 2 * (2 * n - 1) * (5 * n * (n - 1) + 2)

private def leftPoly (n k : ℚ) : ℚ :=
  (10 - 12 * n) * n ^ 2 + (26 * n - 15) * n * k + (6 - 18 * n) * k ^ 2 + 4 * k ^ 3

private def leftCert (n k : ℕ) : ℚ :=
  (k : ℚ) ^ 3 * leftPoly n k / ((n : ℚ) ^ 2 * (2 * ((n : ℚ) - k) - 1)) * leftTerm n k

private def rightCert (n k : ℕ) : ℚ :=
  (k : ℚ) ^ 4 * (24 - 36 * (n : ℚ)) / (((n : ℚ) + k) * ((n : ℚ) + k - 1)) * rightTerm n k

private theorem left_tel (m k : ℕ) :
    (((m + 2 : ℕ) : ℚ)) ^ 3 * leftTerm (m + 2) k -
        midCoeff (m + 2 : ℕ) * leftTerm (m + 1) k +
        64 * (((m + 1 : ℕ) : ℚ)) ^ 3 * leftTerm m k =
      leftCert (m + 2) (k + 1) - leftCert (m + 2) k := by
  rw [leftCert, leftCert, left_shift, left_prev m k, left_prev (m + 1) k]
  push_cast
  rw [show (m : ℚ) + 1 + 1 = (m : ℚ) + 2 by ring]
  have h1 := odd_sub_ne (((m + 1 : ℕ) : ℤ) - k)
  have h2 := odd_sub_ne (((m + 2 : ℕ) : ℤ) - k)
  push_cast at h1 h2
  have h3 : 2 * ((m : ℚ) + 2 - ((k : ℚ) + 1)) - 1 = 2 * ((m : ℚ) + 1 - k) - 1 := by ring
  rw [h3]
  unfold midCoeff leftPoly
  field_simp [h1, h2]
  ring

private theorem right_tel (m k : ℕ) :
    (((m + 2 : ℕ) : ℚ)) ^ 3 * rightTerm (m + 2) k -
        midCoeff (m + 2 : ℕ) * rightTerm (m + 1) k +
        64 * (((m + 1 : ℕ) : ℚ)) ^ 3 * rightTerm m k =
      rightCert (m + 2) (k + 1) - rightCert (m + 2) k := by
  rw [rightCert, rightCert, right_shift, right_prev m k, right_prev (m + 1) k]
  push_cast
  rw [show (m : ℚ) + 1 + 1 = (m : ℚ) + 2 by ring]
  rw [show (m : ℚ) + 2 + ((k : ℚ) + 1) = (m : ℚ) + 2 + k + 1 by ring,
    add_sub_cancel_right,
    show (m : ℚ) + 2 + k - 1 = (m : ℚ) + 1 + k by ring]
  unfold midCoeff
  field_simp
  ring

private def sumTerm (f : ℕ → ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), f n k

private def recurrence (f : ℕ → ℚ) : Prop :=
  ∀ m : ℕ, (((m + 2 : ℕ) : ℚ)) ^ 3 * f (m + 2) -
      midCoeff (m + 2 : ℕ) * f (m + 1) + 64 * (((m + 1 : ℕ) : ℚ)) ^ 3 * f m = 0

private theorem sumTerm_recurrence (f G : ℕ → ℕ → ℚ)
    (support : ∀ {n k}, n < k → f n k = 0)
    (hzero : ∀ m, G (m + 2) 0 = 0)
    (hend : ∀ m, G (m + 2) (m + 3) = 0)
    (htel : ∀ m k : ℕ, (((m + 2 : ℕ) : ℚ)) ^ 3 * f (m + 2) k -
      midCoeff (m + 2 : ℕ) * f (m + 1) k + 64 * (((m + 1 : ℕ) : ℚ)) ^ 3 * f m k =
        G (m + 2) (k + 1) - G (m + 2) k) :
    recurrence (sumTerm f) := by
  intro m
  have extend (n : ℕ) (hn : n ≤ m + 2) : sumTerm f n = ∑ k ∈ range (m + 3), f n k := by
    apply sum_subset (range_subset_range.mpr (by omega))
    intro k _ hk
    exact support (by simpa using hk)
  rw [extend (m + 1) (by omega), extend m (by omega)]
  change (((m + 2 : ℕ) : ℚ)) ^ 3 * (∑ k ∈ range (m + 3), f (m + 2) k) -
      midCoeff (m + 2 : ℕ) * (∑ k ∈ range (m + 3), f (m + 1) k) +
        64 * (((m + 1 : ℕ) : ℚ)) ^ 3 * (∑ k ∈ range (m + 3), f m k) = 0
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, htel, sum_range_sub,
    hzero, hend, sub_self]

private theorem left_recurrence : recurrence (sumTerm leftTerm) :=
  sumTerm_recurrence leftTerm leftCert leftTerm_zero
    (by intro m; simp [leftCert])
    (by intro m; simp [leftCert, leftTerm_zero (by omega : m + 2 < m + 3)])
    left_tel

private theorem right_recurrence : recurrence (sumTerm rightTerm) :=
  sumTerm_recurrence rightTerm rightCert (fun h => rightTerm_zero (by omega))
    (by intro m; simp [rightCert])
    (by intro m; simp [rightCert, rightTerm_zero (by omega : m + 2 < 2 * (m + 3))])
    right_tel

private theorem sums_eq (n : ℕ) : sumTerm leftTerm n = sumTerm rightTerm n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [sumTerm, sum_range_succ, leftTerm, rightTerm, central, invFac, weight, fac]
  | one =>
    norm_num [sumTerm, sum_range_succ, leftTerm, rightTerm, central, invFac, weight, fac,
      Nat.factorial_succ]
  | more m hm hm1 =>
    have hL := left_recurrence m
    have hR := right_recurrence m
    rw [hm, hm1] at hL
    apply mul_left_cancel₀ (a := (((m + 2 : ℕ) : ℚ)) ^ 3) (by positivity)
    linear_combination hL - hR

private theorem left_sum_eq (n : ℕ) : (domb n : ℚ) = sumTerm leftTerm n := by
  simp only [domb, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, sumTerm]
  exact sum_congr rfl fun k hk => (leftTerm_choose (Nat.le_of_lt_succ (mem_range.mp hk))).symm

private theorem right_sum_eq (n : ℕ) :
    sumTerm rightTerm n =
      ((∑ k ∈ range (n / 2 + 1), (4 : ℤ) ^ (n - 2 * k) *
        (((2 * k).choose k ^ 2 * (3 * k).choose k : ℕ) : ℤ) * ((n + k).choose (3 * k) : ℤ) : ℤ) : ℚ) := by
  rw [sumTerm]
  calc
    _ = ∑ k ∈ range (n / 2 + 1), rightTerm n k := by
      symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k _ hk
      apply rightTerm_zero
      rw [mem_range] at hk
      omega
    _ = _ := by
      push_cast
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      exact rightTerm_choose (by omega)

end OMA.A228289H1

/-- Sun's finite binomial expansion of the Domb numbers. -/
theorem OMA.solution : OMA.R_oeis_a228289_R1.H1 := by
  intro n
  apply Int.cast_injective (α := ℚ)
  rw [OMA.A228289H1.left_sum_eq, OMA.A228289H1.sums_eq, OMA.A228289H1.right_sum_eq]
