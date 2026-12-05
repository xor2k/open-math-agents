import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1.H2 := by
  intro S
  let n : ℕ := S.sup (Nat.log 2) + 1
  let weight (x j : ℕ) : ℝ :=
    if 2 ^ j ≤ x ∧ x < 2 ^ (j + 1) then ((2 : ℝ) ^ j)⁻¹ else 0
  have weight_nonneg (x j : ℕ) : 0 ≤ weight x j := by
    change 0 ≤ if 2 ^ j ≤ x ∧ x < 2 ^ (j + 1) then ((2 : ℝ) ^ j)⁻¹ else 0
    split
    · positivity
    · exact le_rfl
  refine ⟨n, ?_⟩
  calc
    (∑ x ∈ S, (x : ℝ)⁻¹) ≤ ∑ x ∈ S, ∑ j ∈ Finset.range n, weight x j := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hx0 : x = 0
      · simp only [hx0, Nat.cast_zero, inv_zero]
        exact Finset.sum_nonneg (fun j _ => weight_nonneg 0 j)
      · have hj : Nat.log 2 x ∈ Finset.range n :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Nat.log 2) hx))
        have hlo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx0
        have hhi : x < 2 ^ (Nat.log 2 x + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) x
        have hreal : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by
          exact_mod_cast hlo
        calc
          (x : ℝ)⁻¹ ≤ ((2 : ℝ) ^ Nat.log 2 x)⁻¹ := by
            have hpos : 0 < (2 : ℝ) ^ Nat.log 2 x := by positivity
            simpa only [one_div] using one_div_le_one_div_of_le hpos hreal
          _ = weight x (Nat.log 2 x) := by
            simp only [weight, if_pos (And.intro hlo hhi)]
          _ ≤ ∑ j ∈ Finset.range n, weight x j :=
            Finset.single_le_sum (fun j _ => weight_nonneg x j) hj
    _ = ∑ j ∈ Finset.range n, ∑ x ∈ S, weight x j := Finset.sum_comm
    _ = ∑ j ∈ Finset.range n,
        ((S.filter (fun x => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))).card : ℝ) /
          (2 : ℝ) ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      change
        (∑ x ∈ S, if 2 ^ j ≤ x ∧ x < 2 ^ (j + 1)
          then ((2 : ℝ) ^ j)⁻¹ else 0) = _
      rw [← Finset.sum_filter (s := S) (fun x : ℕ => 2 ^ j ≤ x ∧ x < 2 ^ (j + 1))
        (fun _ : ℕ => ((2 : ℝ) ^ j)⁻¹)]
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
