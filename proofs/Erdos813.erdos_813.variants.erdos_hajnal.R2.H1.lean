import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R2
import Mathlib

/-!
Integer bounds `n ≤ C h³` and `h² ≤ C n` with `C ≥ 1` give `n^{1/3} ≤ C h` and `h ≤ C n^{1/2}`
by monotonicity of real roots.
-/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2.H1 := by
  rintro ⟨C, N₀, hC, h⟩
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  constructor
  · refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨h1, -⟩ := h n hn
    have h1' : (n : ℝ) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ 3 := by exact_mod_cast h1
    have hh : (0 : ℝ) ≤ (Erdos813.h n : ℝ) := by positivity
    have h2 : (n : ℝ) ≤ ((C : ℝ) * Erdos813.h n) ^ 3 := by
      calc (n : ℝ) ≤ (C : ℝ) * (Erdos813.h n : ℝ) ^ 3 := h1'
        _ ≤ (C : ℝ) ^ 3 * (Erdos813.h n : ℝ) ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C - 1) (by linarith : (0:ℝ) ≤ C), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ C - 1) (by linarith : (0:ℝ) ≤ C)) (by linarith : (0:ℝ) ≤ C)]
        _ = _ := by ring
    have h3 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (((C : ℝ) * Erdos813.h n) ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (((C : ℝ) * Erdos813.h n) ^ 3) ^ (1 / 3 : ℝ) = (C : ℝ) * Erdos813.h n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hh]
    linarith
  · refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨-, h1⟩ := h n hn
    have h1' : (Erdos813.h n : ℝ) ^ 2 ≤ (C : ℝ) * n := by exact_mod_cast h1
    have hh : (0 : ℝ) ≤ (Erdos813.h n : ℝ) := by positivity
    have h2 : (Erdos813.h n : ℝ) ≤ Real.sqrt (((C : ℝ) ^ 2) * n) := by
      apply Real.le_sqrt_of_sq_le
      calc (Erdos813.h n : ℝ) ^ 2 ≤ (C : ℝ) * n := h1'
        _ ≤ (C : ℝ) ^ 2 * n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h2
    rw [Real.norm_of_nonneg hh, Real.norm_of_nonneg (by positivity), ← Real.sqrt_eq_rpow]
    · exact h2
