import OMAStatements.S_mo_285112
import Mathlib

open OMA.S_mo_285112

theorem OMA.solution : type_of% @OMA.S_mo_285112.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · rw [HahnSeries.single_mul_single]; simp
    · intro n
      change (HahnSeries.single n (1 : k)).coeff (-1) = if n = -1 then 1 else 0
      rw [HahnSeries.coeff_single]
      by_cases h : n = -1
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro f; unfold formalDerivCoeff; simp
  · intro d b
    have hsum1 : ∑ m ∈ Finset.range (d + 2),
        (if hm : m ≤ d then b ⟨m, by omega⟩ else 0) = ∑ i : Fin (d + 1), b i := by
      rw [Finset.sum_range_succ]
      simp only [show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _
      simp [show i.1 ≤ d by omega]
    have hsum2 : ∑ m ∈ Finset.range (d + 2),
        (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0) = ∑ i : Fin (d + 1), b i := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0 ∧ 0 - 1 ≤ d) by omega, ↓reduceDIte, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro i _
      simp only [show 1 ≤ i.1 + 1 by omega, Nat.add_sub_cancel, show i.1 ≤ d by omega,
        and_self, ↓reduceDIte]
    have htot : ∑ m ∈ Finset.range (d + 2), kunnethDisc b m = 2 * ∑ i : Fin (d + 1), b i := by
      unfold kunnethDisc
      rw [Finset.sum_add_distrib, hsum1, hsum2]; ring
    have heul : ∑ m ∈ Finset.range (d + 2), (-1 : ℤ) ^ m * kunnethDisc b m = 0 := by
      unfold kunnethDisc
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ m ∈ Finset.range (d + 2),
          (-1 : ℤ) ^ m * (if hm : m ≤ d then b ⟨m, by omega⟩ else 0) =
          ∑ i : Fin (d + 1), (-1 : ℤ) ^ i.1 * b i := by
        rw [Finset.sum_range_succ]
        simp only [show ¬ (d + 1 ≤ d) by omega, ↓reduceDIte, mul_zero, add_zero]
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _
        simp [show i.1 ≤ d by omega]
      have h2 : ∑ m ∈ Finset.range (d + 2),
          (-1 : ℤ) ^ m * (if hm : 1 ≤ m ∧ m - 1 ≤ d then b ⟨m - 1, by omega⟩ else 0) =
          -(∑ i : Fin (d + 1), (-1 : ℤ) ^ i.1 * b i) := by
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0 ∧ 0 - 1 ≤ d) by omega, ↓reduceDIte, mul_zero, add_zero]
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        simp only [show 1 ≤ i.1 + 1 by omega, Nat.add_sub_cancel, show i.1 ≤ d by omega,
          and_self, ↓reduceDIte, pow_succ]
        ring
      rw [h1, h2, add_neg_cancel]
    exact ⟨htot, heul⟩
  · decide
