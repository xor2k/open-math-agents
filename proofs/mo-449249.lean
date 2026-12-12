import OMAStatements.S_mo_449249
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Real Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449249.main) := by
  intro h
  specialize h 8 (by norm_num)
  have ha : (-1 / 2 : ℝ) < 0 := by norm_num
  have hg := Integrable.const_mul (integrableOn_exp_mul_Ioi ha 0) (1 / 4 : ℝ)
  have hb : (1 : ℝ) ≤ ∫ s in Ioi (0 : ℝ), (1 / 4 : ℝ) * exp (-1 / 2 * s) := by
    refine h.ge.trans (setIntegral_mono_on (integrable_of_integral_eq_one h) hg
      measurableSet_Ioi ?_)
    intro s hs
    change 0 < s at hs
    have hr : s ^ 2 / (s + 1) ≤ √(2 * π * s ^ 3) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      calc
        _ ≤ 1 * s ^ 3 := by
          field_simp
          nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
    have he : 5 + 16 / s ≤ exp (4 + 16 / s) := by
      linarith [Real.add_one_le_exp (4 + 16 / s)]
    have hk : 32 ≤ exp (4 + 16 / s) ^ 2 * √(2 * π * s ^ 3) := by
      calc
        _ ≤ (5 + 16 / s) ^ 2 * (s ^ 2 / (s + 1)) := by
          field_simp
          nlinarith [sq_nonneg s]
        _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) hr
          (by positivity) (by positivity)
    change 8 * exp (-(8 + s) ^ 2 / (2 * s)) / √(2 * π * s ^ 3) ≤
      1 / 4 * exp (-1 / 2 * s)
    rw [show -(8 + s) ^ 2 / (2 * s) = -1 / 2 * s - (4 + 16 / s) * 2 by
          field_simp
          ring, exp_sub, mul_two, exp_add, ← sq]
    field_simp at hk ⊢
    linarith
  rw [integral_const_mul, integral_exp_mul_Ioi ha] at hb
  norm_num at hb
