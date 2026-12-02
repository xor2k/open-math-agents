import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1
import Mathlib

/-! The integer-ratio bounds make the nonnegative relative deficit tend to zero. -/

open Filter ZetaZeros

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h
  let total (T : ℝ) : ℝ := N riemannZeta T (2 * T)
  let distinct (T : ℝ) : ℝ := Nd riemannZeta T (2 * T)
  let o (T : ℝ) : ℝ := max 0 ((total T - distinct T) / total T)
  have total_nonneg (T : ℝ) : 0 ≤ total T := Nat.cast_nonneg _
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    have hk_pos : 0 < k := by exact_mod_cast (inv_pos.mpr hε).trans hk
    obtain ⟨T₀, hT₀⟩ := h k hk_pos
    have hεk : 1 ≤ ε * ((k : ℝ) + 1) := by
      calc
        1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
        _ ≤ ε * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    refine eventually_atTop.mpr ⟨T₀, fun T hT => ?_⟩
    have ho : 0 ≤ o T := le_max_left _ _
    change ‖o T‖ ≤ ε * ‖(1 : ℝ)‖
    rw [norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg ho]
    by_cases hzero : total T = 0
    · simpa [o, hzero] using hε.le
    · have hpos : 0 < total T := lt_of_le_of_ne (total_nonneg T) (Ne.symm hzero)
      have hcounts : (k : ℝ) * total T ≤ ((k : ℝ) + 1) * distinct T := by
        dsimp [total, distinct]
        exact_mod_cast hT₀ T hT
      have hdeficit : total T - distinct T ≤ ε * total T := by
        apply (mul_le_mul_iff_right₀ (show 0 < (k : ℝ) + 1 by positivity)).mp
        nlinarith only [hcounts, mul_le_mul_of_nonneg_right hεk hpos.le]
      exact max_le hε.le ((div_le_iff₀ hpos).mpr hdeficit)
  · intro T _
    change (1 - o T) * total T ≤ distinct T
    by_cases hzero : total T = 0
    · rw [hzero, mul_zero]
      exact Nat.cast_nonneg _
    · have hpos : 0 < total T := lt_of_le_of_ne (total_nonneg T) (Ne.symm hzero)
      have hdeficit : total T - distinct T ≤ o T * total T :=
        (div_le_iff₀ hpos).mp (le_max_right _ _)
      linarith only [hdeficit]
