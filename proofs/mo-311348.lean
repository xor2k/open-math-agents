import OMAStatements.S_mo_311348
import Mathlib.Probability.Distributions.Poisson.Basic

namespace OMA.Proof_mo_311348

open OMA.S_mo_311348 MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private noncomputable def poissonPolynomial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ)

private lemma poissonPolynomial_succ (n : ℕ) (x : ℝ) :
    poissonPolynomial (n + 1) x = poissonPolynomial n x + x ^ n / (n.factorial : ℝ) :=
  Finset.sum_range_succ _ _

private lemma poissonPolynomial_zero (n : ℕ) :
    poissonPolynomial (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [poissonPolynomial]
  | succ n ih =>
    rw [poissonPolynomial_succ (n + 1), ih]
    simp

private lemma hasDerivAt_poissonPolynomial (n : ℕ) (x : ℝ) :
    HasDerivAt (poissonPolynomial (n + 1)) (poissonPolynomial n x) x := by
  induction n with
  | zero =>
    rw [show poissonPolynomial (0 + 1) = fun _ => 1 by
      funext y
      simp [poissonPolynomial]]
    simpa [poissonPolynomial] using (hasDerivAt_const x (1 : ℝ))
  | succ n ih =>
    have hterm : HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n + 1).factorial : ℝ))
        (x ^ n / (n.factorial : ℝ)) x := by
      refine ((hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      exact mul_div_mul_left _ _ (by positivity)
    rw [show poissonPolynomial (n + 1 + 1) = _ from funext (poissonPolynomial_succ (n + 1)),
      poissonPolynomial_succ n x]
    exact ih.fun_add hterm

private lemma hasDerivAt_tail (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-y) * poissonPolynomial (n + 1) y)
      (mass n x) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    exact (hasDerivAt_neg x).exp.congr_deriv (by simp)
  refine ((he.fun_mul (hasDerivAt_poissonPolynomial n x)).const_sub 1).congr_deriv ?_
  rw [poissonPolynomial_succ n x, mass, mul_div_assoc]
  ring

private lemma continuous_mass (n : ℕ) : Continuous (mass n) := by
  unfold mass
  fun_prop

private lemma ageWeight_eq_closedWeight (a : ℝ) (n : ℕ) :
    ageWeight a n = closedWeight a n := by
  rw [ageWeight, intervalIntegral.integral_div,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_tail n x)
      ((continuous_mass n).intervalIntegrable _ _)]
  simp only [poissonPolynomial_zero, neg_zero, Real.exp_zero, one_mul, sub_self, sub_zero]
  rfl

private lemma marks_eq_gaussian (mean : ℝ) (variance : ℝ≥0) (n : ℕ) :
    marks mean variance n = gaussianReal ((n : ℝ) * mean) ((n : ℝ≥0) * variance) := by
  induction n with
  | zero => simp [marks, gaussianReal_zero_var]
  | succ n ih =>
    rw [marks, ih, gaussianReal_conv_gaussianReal]
    simp only [Nat.cast_succ, add_mul, one_mul]

private lemma tsum_ageWeight {a : ℝ} (ha : 0 < a) :
    ∑' n : ℕ, ENNReal.ofReal (ageWeight a n) = 1 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 a)
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Ioc 0 a := ae_restrict_mem measurableSet_Ioc
  have hnonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mass n x / a := by
    unfold mass
    positivity
  have hcont (n : ℕ) : Continuous (fun x => mass n x / a) :=
    (continuous_mass n).div_const a
  have hweight (n : ℕ) : ENNReal.ofReal (ageWeight a n) =
      ∫⁻ x, ENNReal.ofReal (mass n x / a) ∂μ := by
    rw [ageWeight, intervalIntegral.integral_of_le ha.le]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hcont n).intervalIntegrable (μ := volume) 0 a).1
      (hae.mono fun _ hx => hnonneg n hx.1.le)
  have hsum : ∀ᵐ x ∂μ, (∑' n : ℕ, ENNReal.ofReal (mass n x / a)) =
      ENNReal.ofReal (1 / a) := by
    filter_upwards [hae] with x hx
    have h : HasSum (fun n => mass n x / a) (1 / a) :=
      (hasSum_one_poissonMeasure ⟨x, hx.1.le⟩).div_const a
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hnonneg n hx.1.le) h.summable, h.tsum_eq]
  simp_rw [hweight]
  rw [← lintegral_tsum (fun n => (hcont n).measurable.ennreal_ofReal.aemeasurable),
    lintegral_congr_ae hsum, lintegral_const]
  simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ ha.ne', ENNReal.ofReal_one]

end OMA.Proof_mo_311348

open OMA.S_mo_311348 OMA.Proof_mo_311348 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_311348.main := by
  intro a mean variance ha
  constructor
  · simp only [observed, ageWeight_eq_closedWeight, marks_eq_gaussian]
  · simpa only [observed, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      marks_eq_gaussian, measure_univ, smul_eq_mul, mul_one] using tsum_ageWeight ha
