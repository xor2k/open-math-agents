import OMAStatements.S_mo_98263
import Mathlib

open MeasureTheory
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hd hf' hxf R δ M samples hR hnet hM y
  set K := 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ with hK
  have hK0 : 0 ≤ K := by positivity
  -- derivative of Fourier transform
  have hder : deriv (𝓕 f) = 𝓕 (fun x : ℝ ↦ (-2 * Real.pi * Complex.I * x) • f x) :=
    Real.deriv_fourier hf hxf
  have hdiff : Differentiable ℝ (𝓕 f) := fun x => (Real.hasDerivAt_fourier hf hxf x).differentiableAt
  have hbound : ∀ x, ‖deriv (𝓕 f) x‖ ≤ K := by
    intro x
    rw [hder]
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans (le_of_eq ?_)
    rw [hK, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    simp only [norm_smul, Complex.norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    simp [abs_of_pos Real.pi_pos]
    ring
  have hlip : ∀ a b, ‖𝓕 f a - 𝓕 f b‖ ≤ K * |a - b| := by
    have hL : LipschitzWith ⟨K, hK0⟩ (𝓕 f) :=
      lipschitzWith_of_nnnorm_deriv_le hdiff (fun x => by
        have := hbound x
        exact_mod_cast this)
    intro a b
    have := hL.dist_le_mul a b
    rw [dist_eq_norm, Real.dist_eq] at this
    exact this
  by_cases hy : |y| ≤ R
  · obtain ⟨s, hs, hsy⟩ := hnet y hy
    refine le_trans ?_ (le_max_left _ _)
    have := hlip y s
    have h2 := hM s hs
    calc ‖𝓕 f y‖ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := by
          have := norm_add_le (𝓕 f s) (𝓕 f y - 𝓕 f s); simpa using this
      _ ≤ M + K * δ := by nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hy
    have h1 := congrFun (Real.fourier_deriv hf hd hf') y
    have h3 : ‖𝓕 (deriv f) y‖ ≤ ∫ x : ℝ, ‖deriv f x‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    rw [h1] at h3
    simp only [norm_smul, Complex.norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs] at h3
    have hI0 : 0 ≤ ∫ x : ℝ, ‖deriv f x‖ := integral_nonneg (fun _ => norm_nonneg _)
    have hy0 : 0 < |y| := lt_trans hR hy
    rw [le_div_iff₀ (by positivity)]
    have hpi := Real.pi_pos
    simp [abs_of_pos hpi] at h3
    nlinarith [norm_nonneg (𝓕 f y), mul_pos hpi hy0]
