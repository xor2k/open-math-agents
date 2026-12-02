import OMAStatements.S_mo_483191
import Mathlib

namespace H483191
open MeasureTheory Set OMA.S_mo_483191
open scoped FourierTransform

theorem four_neg (f : ℝ → ℝ) (he : Function.Even f) (t : ℝ) :
    𝓕 (fun y => (f y : ℂ)) (-t) = 𝓕 (fun y => (f y : ℂ)) t := by
  have := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := ℝ))
    (fun y => (f y : ℂ)) t
  simp only [Function.comp_def, LinearIsometryEquiv.coe_neg] at this
  simp only [Pi.neg_apply, he _] at this
  exact this.symm

theorem four_conj (f : ℝ → ℝ) (t : ℝ) :
    starRingEnd ℂ (𝓕 (fun y => (f y : ℂ)) t) = 𝓕 (fun y => (f y : ℂ)) (-t) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  congr 1; ext v
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

theorem im_zero (f : ℝ → ℝ) (he : Function.Even f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).im = 0 := by
  have h := (four_conj f t).trans (four_neg f he t)
  exact Complex.conj_eq_iff_im.mp h


noncomputable def S (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f y * sineKernel x y

theorem sineKernel_neg (x y : ℝ) : sineKernel (-x) y = - sineKernel x y := by
  unfold sineKernel; split_ifs <;> simp [Real.sin_neg, neg_div]

theorem S_neg (f : ℝ → ℝ) (x : ℝ) : S f (-x) = - S f x := by
  simp only [S, sineKernel_neg, mul_neg, integral_neg]

theorem total_int (f : ℝ → ℝ) (hc : Continuous f)
    (hi : Integrable f) (hF : Integrable (𝓕 (fun y => (f y : ℂ)))) :
    ∫ t, (𝓕 (fun y => (f y : ℂ)) t).re = f 0 := by
  have h := (Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq hi.ofReal hF
  have h0 := congrFun h 0
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq] at h0
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] at h0
  have h1 : ∫ t, (𝓕 (fun y => (f y : ℂ)) t).re = (∫ t, 𝓕 (fun y => (f y : ℂ)) t).re :=
    integral_re hF
  rw [h1]
  have h2 : (fun y => (f y : ℂ)) = Complex.ofReal ∘ f := rfl
  rw [h2, h0]
  simp

theorem half (f : ℝ → ℝ) (he : Function.Even f) (hc : Continuous f)
    (hi : Integrable f) (hF : Integrable (𝓕 (fun y => (f y : ℂ)))) :
    ∫ t in Iic 0, (𝓕 (fun y => (f y : ℂ)) t).re = f 0 / 2 := by
  have hg : Integrable (fun t => (𝓕 (fun y => (f y : ℂ)) t).re) := hF.re
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn
  rw [total_int f hc hi hF] at h1
  have h2 : ∫ t in Ioi (0:ℝ), (𝓕 (fun y => (f y : ℂ)) t).re = ∫ t in Iic 0, (𝓕 (fun y => (f y : ℂ)) t).re := by
    have h0 := integral_comp_neg_Iic (0:ℝ) (fun t => (𝓕 (fun y => (f y : ℂ)) t).re)
    rw [neg_zero] at h0
    rw [← h0]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    simp only [four_neg f he]
  rw [h2] at h1; linarith

theorem reF (f : ℝ → ℝ) (hi : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y, f y * Real.cos (2 * Real.pi * y * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hint : Integrable (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) • (f v : ℂ)) := by
    refine (hi.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall fun v => by
        rw [Complex.norm_exp_ofReal_mul_I]
  rw [← RCLike.re_to_complex, ← integral_re hint]
  simp only [RCLike.re_to_complex]
  congr 1; ext v
  rw [smul_eq_mul, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [show -2 * Real.pi * v * t = -(2 * Real.pi * v * t) by ring, Real.cos_neg]

theorem inner (x y : ℝ) : ∫ t in (0:ℝ)..x, Real.cos (2 * Real.pi * y * t) = sineKernel x y := by
  unfold sineKernel
  split_ifs with hy
  · simp [hy]
  · have hc : 2 * Real.pi * y ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hc, integral_cos]
    simp [div_eq_inv_mul]

/-- key identity -/
theorem cum_eq (f : ℝ → ℝ) (he : Function.Even f) (hc : Continuous f)
    (hi : Integrable f) (hF : Integrable (𝓕 (fun y => (f y : ℂ)))) (x : ℝ) :
    ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re = f 0 / 2 + S f x := by
  have hg : Integrable (fun t => (𝓕 (fun y => (f y : ℂ)) t).re) := hF.re
  have h1 := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := x) hg.integrableOn hg.integrableOn
  rw [half f he hc hi hF] at h1
  have h3 : ∫ t in (0:ℝ)..x, (𝓕 (fun y => (f y : ℂ)) t).re = S f x := by
    simp only [reF f hi]
    rw [intervalIntegral_integral_swap]
    · unfold S
      congr 1; ext y
      rw [intervalIntegral.integral_const_mul, inner]
    · have : IsFiniteMeasure (volume.restrict (Set.uIoc (0:ℝ) x)) := by
        rw [Set.uIoc]; infer_instance
      have : Integrable (fun z : ℝ × ℝ => (1:ℝ) * |f z.2|) ((volume.restrict (Set.uIoc 0 x)).prod volume) :=
        Integrable.mul_prod (integrable_const 1) hi.abs
      refine this.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (hc.comp continuous_snd).aestronglyMeasurable.mul (by fun_prop : Continuous fun z : ℝ × ℝ => Real.cos (2 * Real.pi * z.2 * z.1)).aestronglyMeasurable
      · show |f z.2 * Real.cos (2 * Real.pi * z.2 * z.1)| ≤ 1 * |f z.2|
        rw [abs_mul, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith

theorem iff_part (f : ℝ → ℝ) (he : Function.Even f) (hc : Continuous f)
    (hi : Integrable f) (hF : Integrable (𝓕 (fun y => (f y : ℂ)))) :
    (∀ x : ℝ, 0 ≤ ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re) ↔
    (∀ x : ℝ, 0 ≤ x → |∫ y, f y * sineKernel x y| ≤ f 0 / 2) := by
  simp only [cum_eq f he hc hi hF]
  change (∀ x, 0 ≤ f 0 / 2 + S f x) ↔ ∀ x, 0 ≤ x → |S f x| ≤ f 0 / 2
  constructor
  · intro h x _
    have h1 := h x
    have h2 := h (-x)
    rw [S_neg] at h2
    rw [abs_le]; constructor <;> linarith
  · intro h x
    rcases le_total 0 x with hx | hx
    · have := (abs_le.mp (h x hx)).1; linarith
    · have := (abs_le.mp (h (-x) (by linarith))).2
      rw [S_neg] at this; linarith

end H483191

theorem OMA.solution : type_of% @OMA.S_mo_483191.main := by
  intro f he hc hi hF
  exact ⟨H483191.im_zero f he, H483191.iff_part f he hc hi hF⟩
