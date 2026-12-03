import OMAStatements.S_mo_155953
import Mathlib

open OMA.S_mo_155953

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    rw [Nat.find_eq_iff]
    constructor <;> intros <;> omega
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have hε_div : ε / ε = 1 := div_self hε_ne
    have hk_mul : 1 < ε * (k : ℝ) := by
      have hm : ε * (1 / ε) < ε * (k : ℝ) := mul_lt_mul_of_pos_left hk hε
      have hl : ε * (1 / ε) = ε / ε := by ring
      rw [hl, hε_div] at hm
      exact hm
    refine ⟨k * k + 1, fun n hn => ?_⟩
    have hkn_nat : k * k < n := by omega
    have hkn : (k : ℝ) * (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn_nat
    set s : ℝ := Real.sqrt (n : ℝ)
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg (n : ℝ)
    have hs_sq : s * s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hk_lt_s : (k : ℝ) < s := by
      by_contra hle
      push_neg at hle
      have h1 : s * s ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_right hle hs_nonneg
      have h2 : (k : ℝ) * s ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hle hk_nonneg
      linarith
    have hs_pos : 0 < s := lt_of_le_of_lt hk_nonneg hk_lt_s
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hdiv_self : s / s = 1 := div_self hs_ne
    have hq_pos : 0 < 1 / s := div_pos zero_lt_one hs_pos
    have h1_lt : 1 < ε * s := lt_trans hk_mul (mul_lt_mul_of_pos_left hk_lt_s hε)
    have hq_lt : 1 / s < ε := by
      have hm : 1 * (1 / s) < (ε * s) * (1 / s) := mul_lt_mul_of_pos_right h1_lt hq_pos
      have hr : (ε * s) * (1 / s) = ε * (s / s) := by ring
      rw [one_mul, hr, hdiv_self, mul_one] at hm
      exact hm
    have hsub : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) = 1 := by push_cast; ring
    change dist ((((n + 1 : ℕ) : ℝ) - (n : ℝ)) / s) 0 < ε
    rw [hsub, Real.dist_eq, sub_zero, abs_of_pos hq_pos]
    exact hq_lt
