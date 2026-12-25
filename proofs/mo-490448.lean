import OMAStatements.S_mo_490448
import Mathlib

namespace OMA_Helpers
open Real MeasureTheory intervalIntegral OMA.S_mo_490448

lemma congr_Ioo {g h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (H : ∀ r ∈ Set.Ioo 0 R, g r = h r) :
    ∫ r in (0 : ℝ)..R, g r = ∫ r in (0 : ℝ)..R, h r := by
  apply intervalIntegral.integral_congr_ae
  have h1 : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ R := by
    simp [ae_iff, measure_singleton]
  filter_upwards [h1] with r hr hm
  rw [Set.uIoc_of_le hR.le] at hm
  exact H r ⟨hm.1, lt_of_le_of_ne hm.2 hr⟩

lemma e4 (f f1 f2 : ℝ → ℝ) (n R : ℝ) (hR : 0 < R) (hn : n ≠ 0)
    (h1 : ∀ r, HasDerivAt f1 (f2 r) r) (hc : Continuous f2)
    (hf : ∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0) :
    euler4 f f1 f2 n R =
      1 / (2 * n) * ((3 * f1 0 - f1 0 ^ 3) - (3 * f1 R - f1 R ^ 3)) := by
  have hc1 : Continuous f1 := continuous_iff_continuousAt.2 fun r => (h1 r).continuousAt
  unfold euler4
  rw [congr_Ioo (h := fun r => -(1 / (2 * n)) * (3 * f2 r - 3 * f1 r ^ 2 * f2 r)) hR]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => -(1 / (2 * n)) * (3 * f1 r - f1 r ^ 3))]
    · ring
    · intro r _
      have := (((h1 r).const_mul 3).sub ((h1 r).pow 3)).const_mul (-(1 / (2 * n)))
      exact this.congr_deriv (by norm_num)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro r hr
    have := hf r hr
    have := Real.pi_ne_zero
    field_simp
    ring

lemma e2 (f f1 f2 : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (h1 : ∀ r, HasDerivAt f1 (f2 r) r) (hc : Continuous f2)
    (hf : ∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0) :
    euler2 f f2 R = f1 0 - f1 R := by
  unfold euler2
  rw [congr_Ioo (h := fun r => -(2 * π) * f2 r) hR]
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h1 r)
        (hc.intervalIntegrable _ _)]
    have := Real.pi_ne_zero
    field_simp
    ring
  · intro r hr
    have := hf r hr
    field_simp

end OMA_Helpers

open Real OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_490448.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f f1 f2 n R hR hn _ h1 hc hf
    have h4 := e4 f f1 f2 n R hR hn h1 hc hf
    have h2 := e2 f f1 f2 R hR h1 hc hf
    refine ⟨h4, ?_, h2, ?_⟩
    · intro a b
      rw [h4, a, b]
      field_simp
      norm_num
    · intro a b
      rw [h2, a, b, sub_zero]
  · intro n R
    simp [OMA.S_mo_490448.euler4]
  · intro n hn
    rw [e4 sin cos _ n (π / 2) (by positivity) hn Real.hasDerivAt_cos (by fun_prop)
      (fun r hr => (Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2, Real.pi_pos])).ne')]
    rw [Real.cos_zero, Real.cos_pi_div_two]
    field_simp
    norm_num
  · rw [e4 sin cos _ 1 π Real.pi_pos one_ne_zero Real.hasDerivAt_cos (by fun_prop)
      (fun r hr => (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne')]
    rw [Real.cos_zero, Real.cos_pi]
    norm_num
  · intro n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have a : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hn'
    have b : 0 < 1 / (n : ℝ) := by positivity
    refine ⟨a.ne, fun z hz => ?_⟩
    rw [hz] at a b
    have a' : z < 1 := by exact_mod_cast a
    have b' : 0 < z := by exact_mod_cast b
    omega
