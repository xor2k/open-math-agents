import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1.H2 := by
  classical
  intro A C h
  let f : ℕ → ℝ := A.indicator (fun n : ℕ => (n : ℝ)⁻¹)
  let g : ℕ → ℝ := fun j => C * 2 * (((j + 2 : ℕ) : ℝ) ^ 2)⁻¹
  have hC : 0 ≤ C := by
    simpa using h 0 (∅ : Finset ℕ) (by simp) (by simp)
  have hf (n : ℕ) : 0 ≤ f n := by
    simp only [f, Set.indicator_apply]
    split_ifs <;> positivity
  have hg_nonneg (j : ℕ) : 0 ≤ g j := by
    dsimp only [g]
    positivity
  have hg : Summable g := by
    have hseries : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    have hshift : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 2).2 hseries
    exact hshift.mul_left (C * 2)
  have hblock (j : ℕ) :
      (∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ (j + 1)), f n) ≤ g j := by
    let B : Finset ℕ := Finset.Ioc (2 ^ j) (2 ^ (j + 1))
    let S : Finset ℕ := B.filter (fun n => n ∈ A)
    have hmem {n : ℕ} (hn : n ∈ S) : (2 : ℕ) ^ j < n ∧ n ≤ 2 ^ (j + 1) := by
      have hnB : n ∈ B := (Finset.mem_filter.mp hn).1
      exact Finset.mem_Ioc.mp hnB
    have hS : S ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      intro n hn
      obtain ⟨hl, hu⟩ := hmem hn
      exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
    have hSA : (S : Set ℕ) ⊆ A := by
      intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    have hcard := h (j + 1) S hS hSA
    have hpow : 0 < (2 : ℝ) ^ j := by positivity
    have hsum : (∑ n ∈ B, f n) = ∑ n ∈ S, (n : ℝ)⁻¹ := by
      simp only [S, Finset.sum_filter, f, Set.indicator_apply]
    change (∑ n ∈ B, f n) ≤ g j
    rw [hsum]
    calc
      (∑ n ∈ S, (n : ℝ)⁻¹) ≤ ∑ _n ∈ S, ((2 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have hle : (2 : ℝ) ^ j ≤ (n : ℝ) := by
          exact_mod_cast (hmem hn).1.le
        exact inv_anti₀ hpow hle
      _ = (S.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (2 : ℝ) ^ (j + 1) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2) *
          ((2 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = g j := by
        have hcast : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by
          change (((j + 1) + 1 : ℕ) : ℝ) = _
          rw [Nat.cast_add, Nat.cast_one]
        rw [← hcast, pow_succ (2 : ℝ) j, div_eq_mul_inv]
        calc
          _ = g j * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j)⁻¹) := by
            dsimp only [g]
            ring
          _ = g j := by rw [mul_inv_cancel₀ (ne_of_gt hpow), mul_one]
  have hpartial (j : ℕ) :
      (∑ n ∈ Finset.Icc (0 : ℕ) (2 ^ j), f n) ≤ 1 + ∑ i ∈ Finset.range j, g i := by
    induction j with
    | zero =>
        have hsmall : Finset.Icc (0 : ℕ) 1 = {0, 1} := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          omega
        have hf₀ : f 0 = 0 := by
          by_cases h₀ : (0 : ℕ) ∈ A <;> simp [f, Set.indicator_apply, h₀]
        have hf₁ : f 1 ≤ 1 := by
          by_cases h₁ : (1 : ℕ) ∈ A <;> simp [f, Set.indicator_apply, h₁]
        simpa [hsmall, Finset.sum_insert, hf₀] using hf₁
    | succ j ih =>
        have hstep : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := by
          rw [pow_succ (2 : ℕ) j]
          omega
        have hsplit : Finset.Icc (0 : ℕ) (2 ^ (j + 1)) =
            Finset.Icc 0 (2 ^ j) ∪ Finset.Ioc (2 ^ j) (2 ^ (j + 1)) := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdis : Disjoint (Finset.Icc (0 : ℕ) (2 ^ j))
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))) := by
          refine Finset.disjoint_left.mpr ?_
          intro n hn hm
          exact (not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hm).1
        change (∑ n ∈ Finset.Icc (0 : ℕ) (2 ^ (j + 1)), f n) ≤
          1 + ∑ i ∈ Finset.range (j + 1), g i
        rw [hsplit, Finset.sum_union hdis, Finset.sum_range_succ]
        simpa only [add_assoc] using add_le_add ih (hblock j)
  change Summable f
  refine summable_of_sum_range_le (c := 1 + ∑' j, g j) hf ?_
  intro n
  calc
    (∑ i ∈ Finset.range n, f i) ≤ ∑ i ∈ Finset.Icc (0 : ℕ) (2 ^ n), f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        have hn : n ≤ (2 : ℕ) ^ n := Nat.le_of_lt Nat.lt_two_pow_self
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le i, (Finset.mem_range.mp hi).le.trans hn⟩
      · intro i _ _
        exact hf i
    _ ≤ 1 + ∑ j ∈ Finset.range n, g j := hpartial n
    _ ≤ 1 + ∑' j, g j :=
      add_le_add (le_refl (1 : ℝ)) (hg.sum_le_tsum (Finset.range n) (fun j _ => hg_nonneg j))
