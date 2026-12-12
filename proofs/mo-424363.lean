import OMAStatements.S_mo_424363
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory
namespace Moments

noncomputable def M (b : ℝ) (n : ℕ) :=
  ∫ x : ℝ, (x + b)^n * Real.exp (-(x^2))

lemma finite (b : ℝ) (n k : ℕ) :
    Integrable (fun x : ℝ => x^k * (x+b)^n * Real.exp (-(x^2))) := by
  induction n generalizing k with
  | zero =>
    simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := (k : ℝ))
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  | succ n ih =>
    refine ((ih (k+1)).add ((ih k).const_mul b)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, pow_succ]
    ring

lemma fin (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (x+b)^n * Real.exp (-(x^2))) := by
  simpa using finite b n 0

lemma step (b : ℝ) (n : ℕ) :
    M b (n+1) = b * M b n + n / 2 * M b (n-1) := by
  have du : ∀ x : ℝ, HasDerivAt (fun y => (y+b)^n) (n * (x+b)^(n-1)) x := by
    intro x
    simpa [Pi.pow_def] using ((hasDerivAt_id' x).add_const b).pow n
  have dv : ∀ x : ℝ, HasDerivAt (fun y => Real.exp (-(y^2)))
      (-2 * x * Real.exp (-(x^2))) x := by
    intro x
    convert (hasDerivAt_pow 2 x).neg.exp using 1
    · rfl
    change -2 * x * Real.exp (-(x^2)) = Real.exp (-(x^2)) * (-((2:ℕ) * x^(2-1)))
    norm_num
    ring
  have e : (fun x : ℝ => (x+b)^n * (-2 * x * Real.exp (-(x^2)))) =
      fun x => -2 * ((x+b)^(n+1) * Real.exp (-(x^2))) +
        (2*b) * ((x+b)^n * Real.exp (-(x^2))) := by
    ext x
    rw [pow_succ]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => (x+b)^n) (v := fun x => Real.exp (-(x^2)))
    (u' := fun x => n * (x+b)^(n-1)) (v' := fun x => -2*x*Real.exp (-(x^2)))
    (fun x _ => du x) (fun x _ => dv x)
    (by simp only [Pi.mul_def, e]
        exact ((fin b (n+1)).const_mul _).add ((fin b n).const_mul _))
    (by simp only [Pi.mul_def, mul_assoc]
        exact (fin b (n-1)).const_mul _) (fin b n)
  rw [e, integral_add ((fin b (n+1)).const_mul _) ((fin b n).const_mul _),
    integral_const_mul, integral_const_mul] at h
  simp_rw [mul_assoc (n : ℝ), integral_const_mul] at h
  unfold M
  linarith

open OMA.S_mo_424363 Complex

lemma base (b : ℝ) : M b 0 = Real.sqrt Real.pi := by
  simpa [M] using integral_gaussian 1

lemma scaled (b : ℝ) (n : ℕ) :
    (2 * I)^n * (M b n : ℂ) =
      (Real.sqrt Real.pi : ℂ) * physHermite n (I * b) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [base, physHermite]
  | one =>
    rw [step b 0, physHermite]
    simp [base]
    ring
  | more n h k =>
    rw [step b (n+1), Nat.add_sub_cancel, physHermite]
    push_cast
    have hi : (2 * I)^2 = -4 := by rw [mul_pow, I_sq]; norm_num
    rw [pow_add _ n 2, hi]
    have q := congrArg (fun z : ℂ => 2 * I * b * z) k
    rw [pow_succ, show 2 * I * b * ((2 * I)^n * (2 * I) * (M b (n+1) : ℂ)) =
        (2 * I)^2 * b * (2 * I)^n * M b (n+1) by ring, hi] at q
    linear_combination q - 2 * (n + 1 : ℂ) * h

end Moments

open Moments Complex

theorem OMA.solution : type_of% @OMA.S_mo_424363.main := by
  intro n b
  rw [← integral_add_right_eq_self (fun x : ℝ =>
    (x : ℂ)^n * Complex.exp (-((x - b : ℂ)^2))) b]
  simp only [ofReal_add, add_sub_cancel_right, zpow_neg, zpow_natCast, mul_assoc]
  rw [← scaled b n, inv_mul_cancel_left₀ (pow_ne_zero n (mul_ne_zero (by norm_num) I_ne_zero))]
  unfold M
  rw [← integral_complex_ofReal]
  simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_exp, ofReal_neg]
