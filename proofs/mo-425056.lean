import OMAStatements.S_mo_425056
import Mathlib

/-!
Proof of the equivalence of formulas (1) and (3) of MathOverflow 425056.

Plan. Write a k = 1/(k+1)^s. Let T K n = Σ_{k ≤ K-n} binom(K+1, K-n-k), which by reflection is
Σ_{m ≤ K-n} binom(K+1, m). Pascal's rule gives T (K+1) n = 2 T K n + binom(K+1, n) for n ≤ K,
and T (K+1) (K+1) = 1. With this, the two finite sums
  L K = Σ_{n ≤ K} 1/2^(n+1) Σ_{k ≤ n} binom(n,k) (-1)^k a k,
  R K = 1/2^(K+1) Σ_{n ≤ K} (-1)^n a n T K n
satisfy the same recursion in K (both gain 1/2^(K+2) Σ_{k ≤ K+1} binom(K+1,k) (-1)^k a k), and
agree at K = 0. This works for any sequence a.
-/

namespace OMA.P_mo_425056

open Finset

/-- The integer weight of formula (3). -/
def T (K n : ℕ) : ℕ := ∑ k ∈ range (K - n + 1), (K + 1).choose (K - n - k)

lemma T_eq (K n : ℕ) : T K n = ∑ m ∈ range (K - n + 1), (K + 1).choose m := by
  unfold T
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  congr 1
  omega

lemma T_succ (K n : ℕ) (h : n ≤ K) : T (K + 1) n = 2 * T K n + (K + 1).choose n := by
  rw [T_eq, T_eq]
  have e : K + 1 - n + 1 = (K - n + 1) + 1 := by omega
  rw [e, Finset.sum_range_succ']
  have hp : ∀ i : ℕ, (K + 1 + 1).choose (i + 1) = (K + 1).choose i + (K + 1).choose (i + 1) :=
    fun i => Nat.choose_succ_succ' (K + 1) i
  rw [Finset.sum_congr rfl (fun i _ => hp i), Finset.sum_add_distrib]
  have h2 : ∑ i ∈ range (K - n + 1), (K + 1).choose (i + 1) + (K + 1).choose 0
      = ∑ m ∈ range (K - n + 1), (K + 1).choose m + (K + 1).choose (K - n + 1) := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
  have h3 : (K + 1).choose (K - n + 1) = (K + 1).choose n := by
    have : K - n + 1 = K + 1 - n := by omega
    rw [this, Nat.choose_symm (by omega)]
  have h4 : (K + 2).choose 0 = (K + 1).choose 0 := by simp
  rw [h4]
  omega

lemma T_self (K : ℕ) : T K K = 1 := by
  simp [T]

lemma key (a : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (K + 1), 1 / (2 : ℂ) ^ (n + 1) *
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k * a k
      = 1 / (2 : ℂ) ^ (K + 1) * ∑ n ∈ range (K + 1), (-1) ^ n * a n * (T K n : ℂ) := by
  induction K with
  | zero => simp [T]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun n => (-1) ^ n * a n * (T (K + 1) n : ℂ))]
    have hs : ∑ n ∈ range (K + 1), (-1) ^ n * a n * (T (K + 1) n : ℂ)
        = 2 * ∑ n ∈ range (K + 1), (-1) ^ n * a n * (T K n : ℂ)
          + ∑ n ∈ range (K + 1), ((K + 1).choose n : ℂ) * (-1) ^ n * a n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_range] at hn
      rw [T_succ K n (by omega)]
      push_cast
      ring
    rw [hs, T_self, Finset.sum_range_succ (fun k => ((K + 1).choose k : ℂ) * (-1) ^ k * a k)]
    simp only [Nat.choose_self, Nat.cast_one]
    field_simp
    ring

end OMA.P_mo_425056

open OMA.P_mo_425056 in
theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro K s
  unfold OMA.S_mo_425056.formula1 OMA.S_mo_425056.formula3
  have h := key (fun k => 1 / ((k : ℂ) + 1) ^ s) K
  have hl : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1) ^ k / ((k : ℂ) + 1) ^ s
      = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1) ^ k * (1 / ((k : ℂ) + 1) ^ s) := by
    intro n
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hr : ∑ n ∈ Finset.range (K + 1), (-1) ^ n / ((n : ℂ) + 1) ^ s *
        ∑ k ∈ Finset.range (K - n + 1), ((K + 1).choose (K - n - k) : ℂ)
      = ∑ n ∈ Finset.range (K + 1), (-1) ^ n * (1 / ((n : ℂ) + 1) ^ s) * (T K n : ℂ) := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [T, Nat.cast_sum]
    ring
  simp only [hl, hr]
  rw [h]
  ring
