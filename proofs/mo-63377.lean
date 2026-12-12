import OMAStatements.S_mo_63377
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set intervalIntegral

namespace OMA.Mo63377

private theorem primitive {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (S_mo_63377.antideriv a f) (f x) x := by
  exact integral_hasDerivAt_right (hf.intervalIntegrable a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem integral_sq_bound {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    (∫ x in a..b, u x * v x) ^ 2 ≤
      (∫ x in a..b, u x ^ 2) * (∫ x in a..b, v x ^ 2) := by
  let A := ∫ x in a..b, u x ^ 2
  let B := ∫ x in a..b, u x * v x
  let C := ∫ x in a..b, v x ^ 2
  have h (t : ℝ) : 0 ≤ A * (t * t) + (2 * B) * t + C := by
    have hu₂ : IntervalIntegrable (fun x => u x ^ 2) volume a b :=
      (hu.pow 2).intervalIntegrable_of_Icc hab
    have huv : IntervalIntegrable (fun x => u x * v x) volume a b :=
      (hu.mul hv).intervalIntegrable_of_Icc hab
    have hv₂ : IntervalIntegrable (fun x => v x ^ 2) volume a b :=
      (hv.pow 2).intervalIntegrable_of_Icc hab
    have heq : (∫ x in a..b, (t * u x + v x) ^ 2) =
        (t * t) * A + (2 * t) * B + C := by
      calc
        _ = ∫ x in a..b, ((t * t) * (u x ^ 2) + (2 * t) * (u x * v x)) +
            v x ^ 2 := by
          apply intervalIntegral.integral_congr
          intro x hx
          ring
        _ = _ := by
          rw [integral_add ((hu₂.const_mul (t * t)).add (huv.const_mul (2 * t))) hv₂,
            integral_add (hu₂.const_mul (t * t)) (huv.const_mul (2 * t))]
          simp only [intervalIntegral.integral_const_mul, A, B, C]
    have hn : 0 ≤ ∫ x in a..b, (t * u x + v x) ^ 2 :=
      intervalIntegral.integral_nonneg_of_ae hab
        (Filter.Eventually.of_forall fun x => sq_nonneg (t * u x + v x))
    rw [heq] at hn
    convert hn using 1 <;> ring
  have hd := discrim_le_zero h
  change B ^ 2 ≤ A * C
  unfold discrim at hd
  nlinarith only [hd]

end OMA.Mo63377

open OMA.S_mo_63377 OMA.Mo63377

theorem OMA.solution : type_of% @OMA.S_mo_63377.main := by
  intro a b hab f hf hmean
  have hFa : antideriv a f a = 0 := by simp [antideriv]
  have hFb : antideriv a f b = 0 := hmean
  have hF : Continuous (antideriv a f) :=
    continuous_iff_continuousAt.mpr fun x => (primitive hf a x).continuousAt
  have hibp (φ : ℝ → ℝ) (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ φ x)
      (hc : ContinuousOn φ (Icc a b)) (hc' : ContinuousOn (deriv φ) (Icc a b)) :
      (∫ x in a..b, f x * φ x) =
        -(∫ x in a..b, antideriv a f x * deriv φ x) := by
    have hd' : ∀ x ∈ uIcc a b, HasDerivAt φ (deriv φ x) x := by
      rw [uIcc_of_le hab]
      exact fun x hx => (hd x hx).hasDerivAt
    have heq := integral_deriv_mul_eq_sub
      (fun x _ => primitive hf a x) hd' (hf.intervalIntegrable a b)
      (hc'.intervalIntegrable_of_Icc (μ := volume) hab)
    have hi : IntervalIntegrable (fun x => f x * φ x) volume a b :=
      (hf.continuousOn.mul hc).intervalIntegrable_of_Icc hab
    have hi' : IntervalIntegrable (fun x => antideriv a f x * deriv φ x) volume a b :=
      (hF.continuousOn.mul hc').intervalIntegrable_of_Icc hab
    rw [integral_add hi hi'] at heq
    simpa [hFa, hFb, eq_neg_iff_add_eq_zero] using heq
  refine ⟨hFa, hFb, ?_, ?_⟩
  · intro φ hd hc hc'
    refine ⟨hibp φ hd hc hc', ?_⟩
    rw [hibp φ hd hc hc', neg_sq]
    exact integral_sq_bound hab hF.continuousOn hc'
  · let φ := antideriv a (fun x => -antideriv a f x)
    have hφ (x : ℝ) : HasDerivAt φ (-antideriv a f x) x :=
      primitive hF.neg a x
    have hφ' : deriv φ = fun x => -antideriv a f x :=
      funext fun x => (hφ x).deriv
    have hφc : Continuous φ :=
      continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
    have hφc' : Continuous (deriv φ) := hφ' ▸ hF.neg
    refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
    · simp [hφ', hFa]
    · simp [hφ', hFb]
    · rw [hibp φ (fun x _ => (hφ x).differentiableAt) hφc.continuousOn
        hφc'.continuousOn, hφ']
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    · simp only [hφ', neg_sq]
