import OMAStatements.S_mo_368396
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory

namespace ZeroExtension

private noncomputable def extend (u : ℝ → ℝ) : ℝ → ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator u

private theorem integral_eq (φ : ℝ → ℝ) (hd : Differentiable ℝ φ)
    (hc : Continuous (deriv φ)) :
    (∫ x : ℝ, extend (fun _ => 1) x * deriv φ x) = φ 1 - φ 0 := by
  calc
    (∫ x : ℝ, extend (fun _ => 1) x * deriv φ x) =
        ∫ x : ℝ, (Set.Ioo (0 : ℝ) 1).indicator (deriv φ) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [extend, hx]
    _ = ∫ x in Set.Ioo (0 : ℝ) 1, deriv φ x :=
      integral_indicator measurableSet_Ioo
    _ = ∫ x in (0 : ℝ)..1, deriv φ x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = φ 1 - φ 0 :=
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x)
        (hc.intervalIntegrable _ _)

end ZeroExtension

open ZeroExtension

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368396.main) := by
  intro h
  have hext (u : ℝ → ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      extend u x = u x := Set.indicator_of_mem hx _
  have hbound : ∃ M : ℝ, ∀ φ : ℝ → ℝ,
      Differentiable ℝ φ → Continuous (deriv φ) → (∀ x : ℝ, |φ x| ≤ 1) →
      |∫ x : ℝ, extend (fun _ => 1) x * deriv φ x| ≤ M := by
    refine ⟨2, fun φ hd hc hb => ?_⟩
    rw [integral_eq φ hd hc]
    calc
      |φ 1 - φ 0| ≤ |φ 1| + |φ 0| := abs_sub _ _
      _ ≤ 2 := by linarith [hb 1, hb 0]
  let φ : ℝ → ℝ := fun x => Real.cos (Real.pi * x)
  have hderiv (x : ℝ) :
      HasDerivAt φ (-Real.sin (Real.pi * x) * Real.pi) x := by
    exact (Real.hasDerivAt_cos (Real.pi * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul Real.pi)
  have hd : Differentiable ℝ φ := fun x => (hderiv x).differentiableAt
  have hc : Continuous (deriv φ) := by
    have heq : deriv φ = fun x => -Real.sin (Real.pi * x) * Real.pi :=
      funext fun x => (hderiv x).deriv
    rw [heq]
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.mul
      continuous_const
  have hz := h extend hext hbound φ hd hc (fun x => Real.abs_cos_le_one _)
  rw [integral_eq φ hd hc] at hz
  norm_num [φ, Real.cos_pi] at hz
