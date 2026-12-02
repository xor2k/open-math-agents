import OMAStatements.S_mo_470760
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff

namespace OMA.S_mo_470760

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def kernel : ℝ → ℝ := bump.normed volume

private lemma kernel_support : Function.support kernel = Metric.ball (0 : ℝ) 1 :=
  bump.support_normed_eq

private lemma kernel_mollifier : IsMollifier kernel := by
  refine ⟨bump.contDiff_normed, bump.hasCompactSupport_normed, bump.nonneg_normed,
    bump.normed_neg, ?_, bump.integral_normed⟩
  rw [kernel_support]
  intro z hz
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
  exact ⟨hz.1.le, hz.2.le⟩

private lemma integrable_kernel_mul {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun z => kernel z * f z) :=
  (kernel_mollifier.1.continuous.mul hf).integrable_of_hasCompactSupport
    (kernel_mollifier.2.1.mul_right)

private lemma kernel_second_moment_pos : 0 < ∫ z, kernel z * z^2 := by
  have h : (1 / 2 : ℝ) ∈ Function.support kernel := by
    rw [kernel_support, Metric.mem_ball, Real.dist_eq]
    norm_num
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (1 / 2 : ℝ))
  · exact kernel_mollifier.1.continuous.mul (continuous_id.pow 2)
  · exact kernel_mollifier.2.1.mul_right
  · intro z
    exact mul_nonneg (kernel_mollifier.2.2.1 z) (sq_nonneg z)
  · exact mul_ne_zero (Function.mem_support.mp h) (by norm_num)

private noncomputable def multiplier (δ : ℝ) := 1 - ∫ z, kernel z * Real.cos (δ*z)

private lemma mollify_cos (δ x : ℝ) :
    mollify kernel Real.cos δ x = (∫ z, kernel z * Real.cos (δ*z)) * Real.cos x := by
  have hs : (∫ z, kernel z * Real.sin (δ*z)) = 0 := by
    have heq : (∫ z, kernel z * Real.sin (δ*z)) = -(∫ z, kernel z * Real.sin (δ*z)) := by
      calc
        (∫ z, kernel z * Real.sin (δ*z)) = ∫ z, kernel (-z) * Real.sin (δ*(-z)) :=
          (integral_neg_eq_self (fun z => kernel z * Real.sin (δ*z)) volume).symm
        _ = ∫ z, -(kernel z * Real.sin (δ*z)) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z => by
            simp [kernel_mollifier.2.2.2.1, mul_neg, Real.sin_neg]
        _ = -(∫ z, kernel z * Real.sin (δ*z)) := integral_neg _
    linarith
  unfold mollify
  simp_rw [Real.cos_sub, mul_add, mul_left_comm (kernel _) (Real.cos x),
    mul_left_comm (kernel _) (Real.sin x)]
  rw [integral_add ((integrable_kernel_mul (by fun_prop)).const_mul _)
    ((integrable_kernel_mul (by fun_prop)).const_mul _)]
  rw [integral_const_mul, integral_const_mul, hs, mul_zero, add_zero, mul_comm]

private lemma cos_error (δ : ℝ) :
    (fun x => Real.cos x - mollify kernel Real.cos δ x) =
      fun x => multiplier δ * Real.cos x := by
  funext x
  rw [mollify_cos, multiplier]
  ring

private noncomputable def secondMoment : ℝ := (2 / Real.pi^2) * ∫ z, kernel z * z^2

private lemma secondMoment_pos : 0 < secondMoment :=
  mul_pos (by positivity) kernel_second_moment_pos

private lemma multiplier_lower (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    δ^2 * secondMoment ≤ multiplier δ := by
  unfold secondMoment multiplier
  have hkernel : Integrable kernel := bump.integrable_normed
  have hcos : Integrable (fun z => kernel z * Real.cos (δ*z)) :=
    integrable_kernel_mul (by fun_prop)
  rw [← mul_assoc, ← integral_const_mul, ← kernel_mollifier.2.2.2.2.2,
    ← integral_sub hkernel hcos]
  apply integral_mono ((integrable_kernel_mul (by fun_prop)).const_mul _) (hkernel.sub hcos)
  intro z
  by_cases hz : kernel z = 0
  · simp [hz]
  · have hz' := kernel_mollifier.2.2.2.2.1 (Function.mem_support.mpr hz)
    have harg : |δ*z| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg hδ]
      have habs : |z| ≤ 1 := abs_le.mpr hz'
      calc
        δ * |z| ≤ 1 * 1 := mul_le_mul hδ' habs (abs_nonneg z) zero_le_one
        _ ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      _ = kernel z * ((2 / Real.pi^2) * (δ*z)^2) := by ring
      _ ≤ kernel z * (1 - Real.cos (δ*z)) := mul_le_mul_of_nonneg_left
        (by linarith [Real.cos_le_one_sub_mul_cos_sq harg]) (kernel_mollifier.2.2.1 z)
      _ = _ := by simp only [Pi.sub_apply, mul_sub, mul_one]

-- adapted from `k220` in proofs/Erdos88.erdos_88.variants.kwan_sah_sauermann_sawhney.R1.H2.lean
private lemma heat_cos_one_zero : heat Real.cos 1 0 = Real.exp (-1) := by
  have hvar : (2 * (1 : ℝ).toNNReal) = 2 := by norm_num
  have hi : Integrable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) (gaussianReal 0 2) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun y => (Complex.norm_exp_ofReal_mul_I y).le)
  have hc : (∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ∂gaussianReal 0 2) =
      Complex.exp (-1) := by
    rw [← show charFun (gaussianReal 0 2) 1 =
      ∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ∂gaussianReal 0 2 by
        simpa only [Complex.ofReal_one, one_mul] using
          charFun_apply_real (μ := gaussianReal 0 2) 1]
    rw [charFun_gaussianReal]
    norm_num
  unfold heat
  rw [hvar]
  simp only [zero_add]
  calc
    _ = (∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I) ∂gaussianReal 0 2).re := by
      simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using integral_re hi
    _ = Real.exp (-1) := by
      rw [hc]
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using Complex.exp_ofReal_re (-1)

private lemma heatValues_upper {u : ℝ → ℝ} {B : ℝ}
    (hu : ∀ x, |u x| ≤ B) (k : ℕ) :
    B ∈ upperBounds (heatValues k u) := by
  rintro a ⟨t,x,ht,ht',rfl⟩
  have hh : |heat u t x| ≤ B := by
    unfold heat
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le_const (μ := gaussianReal 0 (2 * t.toNNReal))
        (f := fun y => u (x+y)) (Filter.Eventually.of_forall fun y => by
          simpa [Real.norm_eq_abs] using hu (x+y)))
  simpa using mul_le_mul (pow_le_one₀ ht.le ht') hh (abs_nonneg _) zero_le_one

end OMA.S_mo_470760

open OMA.S_mo_470760 in
theorem OMA.solution : type_of% @OMA.S_mo_470760.main := by
  have hu₁ : (1 : ℝ) ∈ upperBounds (heatValues 1 Real.cos) :=
    heatValues_upper Real.abs_cos_le_one 1
  have hu : heatNorm 1 Real.cos ≤ 1 := by
    exact csSup_le (s := heatValues 1 Real.cos) ⟨_, 1, 0, zero_lt_one, le_rfl, rfl⟩
      (fun _ ha => hu₁ ha)
  have he (δ : ℝ) : BddAbove (heatValues 3 (fun x =>
      Real.cos x - mollify kernel Real.cos δ x)) := by
    rw [cos_error]
    refine ⟨|multiplier δ|, heatValues_upper (fun x => ?_) 3⟩
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
  refine ⟨kernel, Real.cos, kernel_mollifier, Real.contDiff_cos, Real.abs_cos_le_one,
    ⟨1, hu₁⟩, fun δ _ => he δ, ?_⟩
  intro C η hC hη
  let K := secondMoment * Real.exp (-1)
  have hK : 0 < K := mul_pos secondMoment_pos (Real.exp_pos _)
  let δ := min 1 (min (η / 2) (K / (2*C)))
  have hδ : 0 < δ :=
    lt_min zero_lt_one (lt_min (half_pos hη) (div_pos hK (by positivity)))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδη : δ < η :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hδK : δ ≤ K / (2*C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδη, ?_⟩
  have hmain : C * δ^2 < K := by
    have hmul : δ * (2*C) ≤ K := (le_div_iff₀ (by positivity)).mp hδK
    have hsq : δ^2 ≤ δ := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hδ₁ hδ.le
    nlinarith [mul_le_mul_of_nonneg_left hsq hC.le]
  have hm := multiplier_lower δ hδ.le hδ₁
  have hheat : heat (fun x => Real.cos x - mollify kernel Real.cos δ x) 1 0 =
      multiplier δ * Real.exp (-1) := by
    rw [cos_error, heat, integral_const_mul, ← heat, heat_cos_one_zero]
  have hsup : |heat (fun x => Real.cos x - mollify kernel Real.cos δ x) 1 0| ≤
      heatNorm 3 (fun x => Real.cos x - mollify kernel Real.cos δ x) := by
    apply le_csSup (he δ)
    exact ⟨1, 0, zero_lt_one, le_rfl, by simp⟩
  calc
    C * δ^4 * heatNorm 1 Real.cos ≤ C * δ^4 := mul_le_of_le_one_right (by positivity) hu
    _ < δ^2 * K := by
      have h := mul_lt_mul_of_pos_left hmain (pow_pos hδ 2)
      linarith only [show δ^2 * (C * δ^2) = C * δ^4 by ring, h]
    _ ≤ multiplier δ * Real.exp (-1) := by
      simpa only [K, ← mul_assoc] using mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ ≤ _ := hheat ▸ (le_abs_self _).trans hsup
