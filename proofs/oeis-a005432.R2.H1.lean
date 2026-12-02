import OMAReductions.R_oeis_a005432_R2
import Mathlib

/-! Taking logarithms of `2^(n² j) ≤ a^(16(j+1)) ≤ 2^(n² (j+2))` gives
`|log a / n² - log 2 / 16| ≤ log 2 / (16 (j+1))`, which is below any `ε` for large `j`. -/

theorem OMA.solution : OMA.R_oeis_a005432_R2.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h j
  obtain ⟨N1, hN1⟩ := h 1
  refine ⟨max (max N N1) 1, fun n hn => ?_⟩
  have hn1 : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hlo, hhi⟩ := hN n hn1
  have hapos : 0 < OMA.S_oeis_a005432.a n := by
    rcases Nat.eq_zero_or_pos (OMA.S_oeis_a005432.a n) with h0 | h0
    · exfalso
      have := (hN1 n hn2).1
      rw [h0] at this
      have h2 : 0 < 2 ^ (n ^ 2 * 1) := by positivity
      simp at this
    · exact h0
  set L := Real.log (OMA.S_oeis_a005432.a n) with hL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (n ^ 2 * j : ℝ) * Real.log 2 ≤ (16 * (j + 1) : ℝ) * L := by
    have h1 : ((2:ℝ) ^ (n ^ 2 * j)) ≤ ((OMA.S_oeis_a005432.a n : ℝ)) ^ (16 * (j + 1)) := by
      exact_mod_cast hlo
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this ⊢
    linarith
  have hhi' : (16 * (j + 1) : ℝ) * L ≤ (n ^ 2 * (j + 2) : ℝ) * Real.log 2 := by
    have h1 : ((OMA.S_oeis_a005432.a n : ℝ)) ^ (16 * (j + 1)) ≤ ((2:ℝ) ^ (n ^ 2 * (j + 2))) := by
      exact_mod_cast hhi
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this ⊢
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [Real.dist_eq, abs_lt]
  have hjε : 1 / ε < (j : ℝ) := hj
  have hε' : 1 < ε * (j + 1) := by
    have := (div_lt_iff₀ hε).mp hjε
    nlinarith
  have key : |L / (n:ℝ)^2 - Real.log 2 / 16| * (16 * (j+1) * (n:ℝ)^2) ≤ Real.log 2 * (n:ℝ)^2 := by
    have e : (L / (n:ℝ)^2 - Real.log 2 / 16) * (16 * (j+1) * (n:ℝ)^2)
        = 16 * (j+1) * L - (j+1) * (n:ℝ)^2 * Real.log 2 := by
      field_simp
    have hm := abs_mul (L / (n:ℝ)^2 - Real.log 2 / 16) (16 * ((j:ℝ)+1) * (n:ℝ)^2)
    rw [abs_of_pos (show 0 < 16 * ((j:ℝ)+1) * (n:ℝ)^2 by positivity), e] at hm
    rw [← hm]
    have : |16 * ((j:ℝ) + 1) * L - ((j:ℝ) + 1) * (n:ℝ) ^ 2 * Real.log 2| ≤ (n:ℝ)^2 * Real.log 2 := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hlt : |L / (n:ℝ)^2 - Real.log 2 / 16| < ε := by
    by_contra hc
    rw [not_lt] at hc
    have h16 : ε * (16 * (j+1) * (n:ℝ)^2) ≤ |L / (n:ℝ)^2 - Real.log 2 / 16| * (16 * (j+1) * (n:ℝ)^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    nlinarith [mul_pos hnpos hj1, mul_pos hnpos hlog2]
  exact abs_lt.mp hlt
