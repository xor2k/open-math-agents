import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1
import Mathlib

/-! The positive part of the deficit in distinct zeros, divided by the total count,
gives the little-o error. -/

open Filter ZetaZeros

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M inst χ hχ
  let n (T : ℝ) := N (DirichletCharacter.LFunction χ) T (2 * T)
  let d (T : ℝ) := Nd (DirichletCharacter.LFunction χ) T (2 * T)
  refine ⟨fun T => max 0 ((n T : ℝ) - d T) / n T, ?_, ?_⟩
  · apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
    intro k
    by_cases hk : k = 0
    · simp [hk]
    have hk₁ : 1 ≤ k := by omega
    obtain ⟨T₀, hT₀⟩ := h M χ hχ k hk₁
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hn : 0 ≤ (n T : ℝ) := Nat.cast_nonneg _
    have hnd : ((k : ℝ) - 1) * n T ≤ (k : ℝ) * d T := by
      have hnat : (k - 1) * n T ≤ k * d T := hT₀ T hT
      exact_mod_cast hnat
    simp only [Pi.one_apply, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_max_left _ _) hn)]
    rcases hn.eq_or_lt with hn₀ | hn₀
    · simp [← hn₀]
    · rw [← mul_div_assoc, div_le_iff₀ hn₀, one_mul,
        mul_max_of_nonneg _ _ (Nat.cast_nonneg k), mul_zero]
      exact max_le hn (by linarith)
  · intro T _
    change (1 - max 0 ((n T : ℝ) - d T) / n T) * n T ≤ (d T : ℝ)
    by_cases hn : (n T : ℝ) = 0
    · simp [hn]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn]
    linarith [le_max_right (0 : ℝ) ((n T : ℝ) - d T)]
