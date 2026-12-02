import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1
import Mathlib

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1
  intro h ε hε hε1
  set n : ℕ := ⌈1 / ε⌉₊ with hn
  obtain ⟨K, hK⟩ := h (n + 1) (by
    have : 1 ≤ n := by
      rw [hn, Nat.one_le_ceil_iff]; positivity
    omega)
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk V _ G hχ hfree hcard => ?_⟩
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub] at hK
  have hn1 : (1 : ℝ) / ε ≤ n := Nat.le_ceil _
  have hmpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq : 1 - ε ≤ (n : ℝ) / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hmpos]
    have : 1 ≤ ε * n := by
      rw [div_le_iff₀ hε] at hn1; linarith
    nlinarith
  have hpow : (1 - ε) ^ k ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ k :=
    pow_le_pow_left₀ (by linarith) hq k
  have hmk : (0 : ℝ) < ((n : ℝ) + 1) ^ k := by positivity
  have hR : (0 : ℝ) ≤ (diagonalRamsey k : ℝ) := by positivity
  have key : ((n : ℝ) / ((n : ℝ) + 1)) ^ k * ((n : ℝ) + 1) ^ k = (n : ℝ) ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ hmpos.ne']
  have h1 : (n + 1) ^ k * Fintype.card V ≤ n ^ k * diagonalRamsey k := by
    have : ((n : ℝ) + 1) ^ k * (Fintype.card V : ℝ) ≤ (n : ℝ) ^ k * (diagonalRamsey k : ℝ) := by
      have := mul_le_mul_of_nonneg_left (hcard.trans (mul_le_mul_of_nonneg_right hpow hR)) hmk.le
      nlinarith
    exact_mod_cast this
  have h2 := hK k hk V G hχ hfree h1
  have h3 : (n : ℝ) ^ k * (diagonalRamsey k : ℝ) < ((n : ℝ) + 1) ^ k * (diagonalGraphRamsey G : ℝ) := by
    exact_mod_cast h2
  show (1 - ε) ^ k * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ)
  have h4 : ((n : ℝ) / ((n : ℝ) + 1)) ^ k * (diagonalRamsey k : ℝ) < (diagonalGraphRamsey G : ℝ) := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul_of_nonneg_left hc hmk.le
    nlinarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hR) h4
