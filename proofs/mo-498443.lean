import OMAStatements.S_mo_498443

/-!
The counterexample has quartic decay on the real axis. This is the obstruction in
Kamynin and Ostrovskii's Corollary 5 (Siberian Mathematical Journal 23, 344–357).
A compound Poisson convolution turns the signed quartic kernel into a probability density.
-/

open MeasureTheory Complex Filter
open scoped MeasureTheory Topology
open OMA.S_mo_498443

namespace OMA.Mo498443

private theorem finite_convPow (ρ : Measure ℝ) [IsFiniteMeasure ρ] (n : ℕ) :
    IsFiniteMeasure (convPow ρ n) := by
  induction n with
  | zero => rw [convPow]; infer_instance
  | succ n ih =>
    let := ih
    rw [convPow]
    infer_instance

private theorem charFun_convPow (ρ : Measure ℝ) [IsFiniteMeasure ρ] (n : ℕ) (t : ℝ) :
    charFun (convPow ρ n) t = charFun ρ t ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    let := finite_convPow ρ n
    rw [convPow, charFun_conv, ih, pow_succ]

private theorem charFun_re (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    (charFun ρ t).re = ∫ x, Real.cos (t * x) ∂ρ := by
  rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re]
  · simp [← ofReal_mul, exp_ofReal_mul_I_re]
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_exp, mul_re]

/-- The cosine doubling formula bounds the defect of a characteristic function at twice the frequency. -/
private theorem one_sub_charFun_re (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    1 - (charFun ρ (2 * t)).re ≤ 4 * (1 - (charFun ρ t).re) := by
  have intCos (s : ℝ) : Integrable (fun x : ℝ => Real.cos (s * x)) ρ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (s * x))
  have hi (s : ℝ) : Integrable (fun x : ℝ => 1 - Real.cos (s * x)) ρ :=
    (integrable_const (1 : ℝ)).sub (intCos s)
  have he (s : ℝ) : (∫ x, 1 - Real.cos (s * x) ∂ρ) = 1 - (charFun ρ s).re := by
    rw [integral_sub (integrable_const (1 : ℝ)) (intCos s), charFun_re]
    simp
  rw [← he, ← he, ← integral_const_mul]
  apply integral_mono (hi _) ((hi _).const_mul _)
  intro x
  dsimp
  rw [mul_assoc, Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos (t * x) - 1)]

private theorem one_sub_norm_charFun_sq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    1 - ‖charFun ρ (2 * t)‖ ^ 2 ≤ 4 * (1 - ‖charFun ρ t‖ ^ 2) := by
  let σ : Measure ℝ := ρ.map ((-1 : ℝ) * ·)
  let : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map (by fun_prop)
  have hs (s : ℝ) : (charFun (ρ.conv σ) s).re = ‖charFun ρ s‖ ^ 2 := by
    rw [charFun_conv, show charFun σ s = _ from charFun_map_mul (-1) s, neg_one_mul,
      charFun_neg, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq]
  simpa only [hs] using one_sub_charFun_re (ρ.conv σ) t

/-- At sufficiently high convolution roots the modulus at a fixed nonzero value is close to one.
The eighth power then absorbs the factor four in the doubling estimate. -/
private theorem norm_charFun_doubling {ν : Measure ℝ} (hν : IsInfinitelyDivisible ν) (t : ℝ) :
    ‖charFun ν t‖ ^ 8 ≤ ‖charFun ν (2 * t)‖ := by
  by_cases h : ‖charFun ν t‖ = 0
  · simp [h]
  have hpos : 0 < ‖charFun ν t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, 0 < n ∧ (7 / 8 : ℝ) ^ n < ‖charFun ν t‖ ^ 2 := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (7 / 8 : ℝ) by norm_num) (by norm_num)).eventually_lt_const
      (pow_pos hpos 2)
    exact (H.and (eventually_gt_atTop 0)).exists.imp fun n hn => ⟨hn.2, hn.1⟩
  obtain ⟨ρ, hρ, rfl⟩ := hν.2 n hn
  let := hρ
  simp only [charFun_convPow, norm_pow] at hn' ⊢
  let a := ‖charFun ρ t‖ ^ 2
  have ha : 7 / 8 ≤ a := by
    by_contra! hlt
    have hle := pow_le_pow_left₀ (pow_nonneg (norm_nonneg (charFun ρ t)) 2) hlt.le n
    rw [← pow_mul, mul_comm 2, pow_mul] at hle
    exact (not_le_of_gt hn') hle
  have ha1 : a ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t)
  have hgeom : 4 ≤ 1 + a + a^2 + a^3 + a^4 + a^5 + a^6 + a^7 := by
    have aux (k : ℕ) : (7 / 8 : ℝ) ^ k ≤ a ^ k := pow_le_pow_left₀ (by norm_num) ha k
    linarith [aux 1, aux 2, aux 3, aux 4, aux 5, aux 6, aux 7,
      show 4 ≤ 1 + (7 / 8 : ℝ) + (7 / 8)^2 + (7 / 8)^3 + (7 / 8)^4 +
        (7 / 8)^5 + (7 / 8)^6 + (7 / 8)^7 by norm_num]
  have ha8 : a ^ 8 ≤ ‖charFun ρ (2 * t)‖ ^ 2 := by
    have H := mul_le_mul_of_nonneg_right hgeom (sub_nonneg.mpr ha1)
    have E : (1 + a + a^2 + a^3 + a^4 + a^5 + a^6 + a^7) * (1 - a) = 1 - a^8 := by ring
    rw [E] at H
    linarith [(one_sub_norm_charFun_sq ρ t).trans H]
  have ha8' : ‖charFun ρ t‖ ^ 8 ≤ ‖charFun ρ (2 * t)‖ := by
    apply (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    simpa only [a, ← pow_mul, mul_comm 2 8] using ha8
  rw [← pow_mul, mul_comm n 8, pow_mul]
  exact pow_le_pow_left₀ (by positivity) ha8' n

private theorem not_quasi_of_fast_decay {μ : Measure ℝ} [IsProbabilityMeasure μ] (a : ℝ) (ha : 0 < a)
    (hμ : ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-a * t ^ 4)) :
    ¬ IsQuasiInfinitelyDivisible μ := by
  intro ⟨ν₁, ν₂, hν₁, hν₂, he⟩
  let := hν₁.1
  let := hν₂.1
  have hc : ContinuousAt (fun t => ‖charFun ν₂ t‖) (0 : ℝ) :=
    continuous_charFun.norm.continuousAt
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let t := δ / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith
  have hb : 0 < ‖charFun ν₂ t‖ := by
    have H := hdist ht'
    simp only [charFun_zero, probReal_univ, ofReal_one, norm_one, Real.dist_eq] at H
    linarith [(abs_lt.mp H).1]
  have hpow (n : ℕ) :
      ‖charFun ν₂ t‖ ^ (8^n : ℕ) ≤ ‖charFun ν₂ ((2:ℝ)^n * t)‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (8 : ℕ), pow_mul, pow_succ (2 : ℝ), mul_right_comm, mul_comm _ (2 : ℝ)]
      exact (pow_le_pow_left₀ (by positivity) ih 8).trans (norm_charFun_doubling hν₂ _)
  have hupper (s : ℝ) : ‖charFun ν₂ s‖ ≤ Real.exp (-a * s ^ 4) := by
    rw [← he, charFun_conv, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one s)).trans (hμ s)
  have hbound (n : ℕ) : (2 : ℝ)^n ≤ -Real.log ‖charFun ν₂ t‖ / (a * t^4) := by
    have H := (hpow n).trans (hupper ((2:ℝ)^n * t))
    rw [← Real.exp_log hb, ← Real.exp_nat_mul, Real.exp_le_exp] at H
    push_cast at H
    rw [mul_pow, ← pow_mul, mul_comm n 4, pow_mul] at H
    norm_num at H
    apply (le_div_iff₀ (by positivity)).2
    rw [show (16:ℝ)^n = 8^n * 2^n by rw [← mul_pow]; norm_num] at H
    have hp : (0 : ℝ) < 8^n := by positivity
    apply le_of_mul_le_mul_left _ hp
    linarith only [H]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (-Real.log ‖charFun ν₂ t‖ / (a * t^4))
    (by norm_num : (1:ℝ) < 2)
  exact (not_lt_of_ge (hbound n)) hn


open scoped FourierTransform ComplexConjugate
open Real

private noncomputable def quartic (z : ℂ) : ℂ := Complex.exp (-z ^ 4)

private noncomputable def shiftedQuartic (y : ℝ) (x : ℝ) : ℂ :=
  quartic ((x : ℂ) + y * I)

private noncomputable def contourFn (r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-((2 * π * r : ℝ) : ℂ) * I * z) * quartic z

private theorem norm_quartic_strip (x y b : ℝ) (hy : |y| ≤ b) :
    ‖shiftedQuartic y x‖ ≤ Real.exp (-x^2 + (6*b^2+1)^2/4) := by
  rw [shiftedQuartic, quartic, Complex.norm_exp, Real.exp_le_exp]
  have hyy : y^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  have E : (((x : ℂ) + (y : ℂ) * I) ^ 4).re = x^4 - 6*x^2*y^2 + y^4 := by
    rw [add_pow]
    norm_num [Finset.sum_range_succ, pow_succ, mul_re, mul_im, Nat.choose]
    ring
  rw [neg_re, E]
  have H := mul_le_mul_of_nonneg_left hyy (show 0 ≤ 6*x^2 by positivity)
  have hh : 0 ≤ (y^2)^2 := sq_nonneg _
  nlinarith only [H, hh, sq_nonneg (x^2 - (6*b^2+1)/2)]

private theorem norm_contourFn (r x y b : ℝ) (hy : |y| ≤ b) :
    ‖contourFn r ((x : ℂ) + y * I)‖ ≤
      Real.exp ((6*b^2+1)^2/4 + |2*π*r| * b) * Real.exp (-x^2) := by
  rw [contourFn, norm_mul, Complex.norm_exp]
  have E : (-((2 * π * r : ℝ) : ℂ) * I * ((x : ℂ) + y * I)).re = 2*π*r*y := by
    simp [mul_re, mul_im, add_re, add_im]
  rw [E]
  have H : 2*π*r*y ≤ |2*π*r| * b := by
    calc
      _ ≤ |(2*π*r)*y| := le_abs_self _
      _ = |2*π*r| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  calc
    _ ≤ Real.exp (|2*π*r| * b) * Real.exp (-x^2 + (6*b^2+1)^2/4) :=
      mul_le_mul (Real.exp_le_exp.mpr H) (norm_quartic_strip x y b hy)
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem integrable_shiftedQuartic (y : ℝ) : Integrable (shiftedQuartic y) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul
    (Real.exp ((6*(|y|)^2+1)^2/4))).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold shiftedQuartic quartic
    fun_prop
  · simpa only [neg_mul, one_mul, ← Real.exp_add, add_comm] using
      norm_quartic_strip x y |y| le_rfl

private theorem integrable_contourFn (r y : ℝ) :
    Integrable (fun x : ℝ => contourFn r ((x : ℂ) + y * I)) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul
    (Real.exp ((6*(|y|)^2+1)^2/4 + |2*π*r| * |y|))).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold contourFn quartic
    fun_prop
  · simpa only [neg_mul, one_mul] using norm_contourFn r x y |y| le_rfl

/-- Shifting the Fourier contour is justified by Gaussian decay on every horizontal strip. -/
private theorem contour_eq (r y : ℝ) :
    (∫ x : ℝ, contourFn r ((x : ℂ) + y * I)) = ∫ x : ℝ, contourFn r x := by
  let hor (s T : ℝ) := ∫ x : ℝ in -T..T, contourFn r ((x : ℂ) + s * I)
  let ver (T : ℝ) := ∫ s : ℝ in (0 : ℝ)..y, contourFn r ((T : ℂ) + s * I)
  have HH (s : ℝ) : Tendsto (hor s) atTop (𝓝 (∫ x : ℝ, contourFn r ((x : ℂ) + s * I))) :=
    intervalIntegral_tendsto_integral (integrable_contourFn r s) tendsto_neg_atTop_atBot tendsto_id
  have HV (ε : ℝ) (hε : ε^2 = 1) : Tendsto (fun T => ver (ε*T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B := Real.exp ((6*|y|^2+1)^2/4 + |2*π*r| * |y|)
    have hk : Tendsto (fun T : ℝ => Real.exp (-T^2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hk.const_mul B).mul_const |y|) (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun T => ?_)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * Real.exp (-T^2)) ?_).trans
    · simp
    · intro s hs
      have hs' : |s| ≤ |y| := by
        simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hs)
      simpa only [B, ofReal_mul, mul_pow, hε, one_mul] using norm_contourFn r (ε*T) s |y| hs'
  have HVp : Tendsto ver atTop (𝓝 0) := by simpa using HV 1 (by norm_num)
  have HVn : Tendsto (fun T => ver (-T)) atTop (𝓝 0) := by simpa using HV (-1) (by norm_num)
  have Eq (T : ℝ) : hor y T = hor 0 T + I * ver T - I * ver (-T) := by
    have H := integral_boundary_rect_eq_zero_of_differentiableOn (contourFn r) (-(T : ℂ))
      ((T : ℂ) + y*I) (by
        apply Differentiable.differentiableOn
        unfold contourFn quartic
        fun_prop)
    simp only [neg_im, ofReal_im, neg_zero, ofReal_zero, zero_mul, add_zero, neg_re,
      ofReal_re, add_re, mul_re, I_re, mul_zero, I_im, sub_zero, add_im, mul_im,
      mul_one, zero_add, smul_eq_mul, ofReal_neg] at H
    simpa [hor, ver] using (show (∫ x : ℝ in -T..T, contourFn r (x+y*I)) =
      (∫ x : ℝ in -T..T, contourFn r x) + I * ver T - I * ver (-T) by
        unfold ver
        push_cast
        linear_combination -H)
  have H := ((HH 0).add (HVp.const_mul I)).sub (HVn.const_mul I)
  simp only [mul_zero, add_zero, sub_zero, ofReal_zero, zero_mul] at H
  exact tendsto_nhds_unique (HH y) (H.congr fun T => (Eq T).symm)

private theorem fourier_shiftedQuartic (y r : ℝ) :
    𝓕 (shiftedQuartic y) r = (Real.exp (-(2*π*r*y)) : ℂ) * 𝓕 (shiftedQuartic 0) r := by
  have h := contour_eq r y
  have E (x : ℝ) :
      contourFn r ((x : ℂ) + y*I) =
        (Real.exp (2*π*r*y) : ℂ) *
          (Complex.exp (↑(-2*π*x*r) * I) * shiftedQuartic y x) := by
    rw [contourFn, ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [I_sq]
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  simp_rw [E, integral_const_mul] at h
  have H0 : (∫ x : ℝ, contourFn r x) =
      ∫ x : ℝ, Complex.exp (↑(-2*π*x*r)*I) * shiftedQuartic 0 x := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [contourFn, shiftedQuartic, ofReal_zero, zero_mul, add_zero]
    congr 2
    push_cast
    ring
  rw [H0] at h
  rw [← h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one,
    one_mul]


private theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hp : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  have hn : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Set.Iic 0) := by
    refine (integrableOn_exp_Iic 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx, neg_neg]
  rw [← integrableOn_univ, ← Set.Ioi_union_Iic (a := (0 : ℝ))]
  exact hp.union hn

private noncomputable def quarticKernelC : ℝ → ℂ := 𝓕 (shiftedQuartic 0)

private theorem continuous_quarticKernelC : Continuous quarticKernelC := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_shiftedQuartic 0)

private theorem quarticKernelC_real (x : ℝ) : ((quarticKernelC x).re : ℂ) = quarticKernelC x := by
  have H : conj (quarticKernelC x) = quarticKernelC x := by
    rw [quarticKernelC, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
    simp_rw [smul_eq_mul, map_mul, ← exp_conj]
    rw [← integral_neg_eq_self]
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [shiftedQuartic, quartic, ofReal_zero, zero_mul, add_zero, ofReal_neg,
      map_mul, conj_ofReal, conj_I, neg_mul, mul_neg, neg_neg]
    norm_num [neg_pow, ← ofReal_ofNat]
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_exp, conj_ofReal]
  apply Complex.ext
  · simp
  · have H' := congrArg Complex.im H
    simpa using (show 0 = (quarticKernelC x).im by simp at H'; linarith)

private noncomputable def quarticKernel (x : ℝ) : ℝ := (quarticKernelC x).re

private theorem quarticKernelC_decay (s : ℝ) :
    ∃ B > 0, ∀ x : ℝ, ‖quarticKernelC x‖ ≤ B * Real.exp (-s * |x|) := by
  let b := s / (2 * π)
  let B := Real.exp ((6*b^2+1)^2/4) * Real.sqrt π
  refine ⟨B, by dsimp [B]; positivity, fun x => ?_⟩
  let y := if 0 ≤ x then -b else b
  have Y : y^2 = b^2 := by dsimp [y]; split <;> simp
  have Z : 2 * π * x * y = -s * |x| := by
    dsimp [y, b]
    split_ifs with h
    · rw [abs_of_nonneg h]
      field_simp [Real.pi_ne_zero]
    · rw [abs_of_neg (lt_of_not_ge h)]
      field_simp [Real.pi_ne_zero]
  have h := fourier_shiftedQuartic y x
  have he : quarticKernelC x = (Real.exp (2*π*x*y) : ℂ) * 𝓕 (shiftedQuartic y) x := by
    rw [h, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      one_mul, quarticKernelC]
  have hB : ‖𝓕 (shiftedQuartic y) x‖ ≤ B := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ ≤ ∫ t : ℝ, Real.exp ((6*b^2+1)^2/4) * Real.exp (-t^2) := by
        apply norm_integral_le_of_norm_le
        · simpa only [neg_mul, one_mul] using
            (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
              (Real.exp ((6*b^2+1)^2/4))
        · filter_upwards with t
          simp only [smul_eq_mul, norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im,
            I_re, I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, ← Real.exp_add]
          simpa only [sq_abs, Y, add_comm] using norm_quartic_strip t y |y| le_rfl
      _ = B := by
        rw [integral_const_mul]
        congr 1
        simpa only [neg_mul, one_mul, div_one] using (integral_gaussian (1:ℝ))

  rw [he, Z, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)

private theorem integrable_quarticKernelC_mul_exp (s : ℝ) :
    Integrable (fun x : ℝ => (Real.exp (s*x) : ℂ) * quarticKernelC x) := by
  obtain ⟨B, hB, h⟩ := quarticKernelC_decay (|s|+1)
  apply (integrable_exp_neg_abs.const_mul B).mono'
    ((Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
      continuous_quarticKernelC.aestronglyMeasurable)
  filter_upwards with x
  change ‖(Real.exp (s*x) : ℂ) * quarticKernelC x‖ ≤ _
  have hs : s*x ≤ |s| * |x| := by rw [← abs_mul]; exact le_abs_self _
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (s*x) * (B * Real.exp (-(|s|+1)*|x|)) :=
      mul_le_mul_of_nonneg_left (h _) (Real.exp_nonneg _)
    _ = B * Real.exp (s*x - (|s|+1)*|x|) := by rw [← mul_left_comm, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hs])) hB.le

private theorem integrable_fourier_shiftedQuartic (y : ℝ) :
    Integrable (𝓕 (shiftedQuartic y)) := by
  have h := integrable_quarticKernelC_mul_exp (-(2*π*y))
  convert h using 1
  ext x
  rw [fourier_shiftedQuartic, quarticKernelC]
  congr 2
  ring_nf

private theorem continuous_shiftedQuartic (y : ℝ) : Continuous (shiftedQuartic y) := by
  unfold shiftedQuartic quartic
  fun_prop

private theorem integral_fourier_zero (f : ℝ → ℂ) :
    𝓕⁻ f 0 = ∫ x, f x := by
  simp [Real.fourier_real_eq_integral_exp_smul, fourierInv_eq_fourier_neg]

/-- Every exponential tilt of the signed quartic kernel has positive total mass. -/
private theorem quarticKernel_laplace (s : ℝ) :
    (∫ x, Real.exp (s*x) * quarticKernel x) = Real.exp (-(s/(2*π))^4) := by
  let y := -s / (2 * π)
  have he : -(2 * π * y) = s := by dsimp [y]; field_simp [Real.pi_ne_zero]
  have H := congrFun ((continuous_shiftedQuartic y).fourierInv_fourier_eq
    (integrable_shiftedQuartic y) (integrable_fourier_shiftedQuartic y)) 0
  rw [integral_fourier_zero] at H
  simp_rw [fourier_shiftedQuartic y, show ∀ x, -(2*π*x*y) = s*x by
    intro x; rw [← he]; ring] at H
  have HR : (fun x => Real.exp (s*x) * quarticKernel x) =
      fun x => ((Real.exp (s*x) : ℂ) * quarticKernelC x).re := by
    funext x
    simp only [quarticKernel, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  change (∫ x, (Real.exp (s*x) : ℂ) * quarticKernelC x) = _ at H
  rw [HR, ← RCLike.re_eq_complex_re, integral_re (integrable_quarticKernelC_mul_exp s),
    RCLike.re_eq_complex_re, H, shiftedQuartic, quartic]
  rw [show (((0 : ℝ) : ℂ) + (y : ℂ)*I)^4 = ((y^4 : ℝ) : ℂ) by
    simp [mul_pow, show I ^ 4 = 1 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, I_sq]; norm_num]]
  rw [← ofReal_neg, ← ofReal_exp, ofReal_re]
  congr 1
  dsimp [y]
  ring


/-- The derivative of the piecewise quadratic convex function used to build the jump density. -/
private noncomputable def clippedSlope (r x : ℝ) : ℝ := max (-1) (min 1 (x/r))

private noncomputable def huber (r x : ℝ) : ℝ :=
  clippedSlope r x * x - r * (clippedSlope r x)^2 / 2

private theorem abs_clippedSlope (r x : ℝ) : |clippedSlope r x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem abs_clippedSlope_le (r x : ℝ) (hr : 0 < r) :
    |clippedSlope r x| ≤ |x|/r := by
  rw [show |x|/r = |x/r| by rw [abs_div, abs_of_pos hr]]
  unfold clippedSlope
  rcases le_or_gt (x/r) (-1) with h | h
  · rw [min_eq_right (h.trans (by norm_num)), max_eq_left h, abs_neg, abs_one]
    exact (by linarith : 1 ≤ -(x/r)).trans (neg_le_abs _)
  rcases le_or_gt (x/r) 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h.le]
  · rw [min_eq_left h'.le, max_eq_right (by norm_num), abs_one]
    exact h'.le.trans (le_abs_self _)

private theorem clippedSlope_of_le {r x : ℝ} (hr : 0 < r) (h : r ≤ x) :
    clippedSlope r x = 1 := by
  unfold clippedSlope
  rw [min_eq_left ((le_div_iff₀ hr).2 (by simpa using h)), max_eq_right (by norm_num)]

private theorem clippedSlope_of_ge {r x : ℝ} (hr : 0 < r) (h : x ≤ -r) :
    clippedSlope r x = -1 := by
  have H : x/r ≤ -1 := (div_le_iff₀ hr).2 (by simpa using h)
  unfold clippedSlope
  rw [min_eq_right (H.trans (by norm_num)), max_eq_left H]

private theorem le_huber (r x s : ℝ) (hr : 0 < r) (hs : |s| ≤ 1) :
    s*x - r*s^2/2 ≤ huber r x := by
  rcases abs_le.mp hs with ⟨hsl, hsu⟩
  rcases le_or_gt x (-r) with h | h
  · unfold huber
    rw [clippedSlope_of_ge hr h]
    nlinarith only [mul_nonneg (show 0 ≤ s+1 by linarith) (show 0 ≤ -r-x by linarith),
      mul_nonneg hr.le (sq_nonneg (s+1))]
  rcases le_or_gt r x with h' | h'
  · unfold huber
    rw [clippedSlope_of_le hr h']
    nlinarith only [mul_nonneg (show 0 ≤ 1-s by linarith) (show 0 ≤ x-r by linarith),
      mul_nonneg hr.le (sq_nonneg (s-1))]
  have hl : -1 ≤ x/r := (le_div_iff₀ hr).2 (by linarith)
  have hu : x/r ≤ 1 := (div_le_iff₀ hr).2 (by linarith)
  unfold huber clippedSlope
  rw [min_eq_right hu, max_eq_right hl]
  have E : (x/r)*x - r*(x/r)^2/2 - (s*x - r*s^2/2) = r*(x/r-s)^2/2 := by
    field_simp
    ring
  linarith [show 0 ≤ r*(x/r-s)^2/2 by positivity]

private theorem huber_nonneg (r x : ℝ) (hr : 0 < r) : 0 ≤ huber r x := by
  simpa using le_huber r x 0 hr (by norm_num)

private theorem huber_le (r x : ℝ) (hr : 0 < r) : huber r x ≤ |x|^2/r := by
  unfold huber
  calc
    _ ≤ clippedSlope r x * x := sub_le_self _ (by positivity)
    _ ≤ |clippedSlope r x| * |x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := by
      simpa only [div_mul_eq_mul_div, ← sq] using
        mul_le_mul_of_nonneg_right (abs_clippedSlope_le r x hr) (abs_nonneg x)

private theorem abs_sub_clippedSlope (r x y : ℝ) (hr : 0 < r) :
    |clippedSlope r (x-y) - clippedSlope r x| ≤ |y|/r := by
  have h : LipschitzWith 1 (fun t : ℝ => max (-1) (min 1 t)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  have H := h.dist_le_mul ((x-y)/r) (x/r)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at H
  exact H.trans_eq (by rw [← sub_div, sub_sub_cancel_left, abs_div, abs_neg, abs_of_pos hr])

private theorem huber_tangent (r x y : ℝ) (hr : 0 < r) :
    0 ≤ huber r (x-y) - huber r x + clippedSlope r x*y ∧
    huber r (x-y) - huber r x + clippedSlope r x*y ≤ y^2/r := by
  constructor
  · have H := le_huber r (x-y) (clippedSlope r x) hr (abs_clippedSlope r x)
    unfold huber at *
    linarith only [H]
  · have H := le_huber r x (clippedSlope r (x-y)) hr (abs_clippedSlope r (x-y))
    have L := abs_sub_clippedSlope r x y hr
    calc
      _ ≤ (clippedSlope r (x-y) - clippedSlope r x) * (-y) := by
        unfold huber at *
        linarith only [H]
      _ ≤ |clippedSlope r (x-y) - clippedSlope r x| * |y| := by
        rw [← abs_neg y, ← abs_mul]; exact le_abs_self _
      _ ≤ _ := by
        simpa only [div_mul_eq_mul_div, ← sq, sq_abs] using
          mul_le_mul_of_nonneg_right L (abs_nonneg y)

private theorem huber_tangent_eq_zero (r x y : ℝ) (hr : 0 < r)
    (h : r + |y| ≤ |x|) :
    huber r (x-y) - huber r x + clippedSlope r x*y = 0 := by
  have H := abs_le.mp (le_refl |y|)
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    unfold huber
    rw [clippedSlope_of_le hr (show r ≤ x-y by linarith),
      clippedSlope_of_le hr (show r ≤ x by linarith [abs_nonneg y])]
    ring
  · rw [abs_of_neg hx] at h
    unfold huber
    rw [clippedSlope_of_ge hr (show x-y ≤ -r by linarith),
      clippedSlope_of_ge hr (show x ≤ -r by linarith [abs_nonneg y])]
    ring

private theorem huber_ge_abs_sub (r x : ℝ) (hr : 0 < r) :
    |x| - r/2 ≤ huber r x := by
  rcases le_or_gt 0 x with h | h
  · simpa [abs_of_nonneg h] using le_huber r x 1 hr (by norm_num)
  · simpa [abs_of_neg h] using le_huber r x (-1) hr (by norm_num)


private noncomputable def radii (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 16 (d 0)
  | n + 1 => max (4 * radii d n) (d (n+1))

private theorem le_radii (d : ℕ → ℝ) (n : ℕ) : d n ≤ radii d n := by
  cases n <;> apply le_max_right

private theorem radii_large (d : ℕ → ℝ) (n : ℕ) : 16 ≤ radii d n := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    exact (by linarith : (16 : ℝ) ≤ 4 * radii d n).trans (le_max_left _ _)

private theorem radii_step (d : ℕ → ℝ) (n : ℕ) :
    4 * radii d n ≤ radii d (n+1) := le_max_left _ _

private theorem radii_mono (d : ℕ → ℝ) : Monotone (radii d) := by
  apply monotone_nat_of_le_succ
  intro n
  linarith [radii_large d n, radii_step d n]

private theorem radii_mul_pow (d : ℕ → ℝ) (n k : ℕ) :
    radii d n * (2:ℝ)^k ≤ radii d (k+n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show k+1+n = k+n+1 by omega]
    have H := radii_step d (k+n)
    have h := radii_large d (k+n)
    linarith

private theorem radii_reciprocal (d : ℕ → ℝ) (n : ℕ) :
    Summable (fun k : ℕ => 1 / radii d (k+n)) ∧
    (∑' k : ℕ, 1 / radii d (k+n)) ≤ 2 / radii d n := by
  have H (k : ℕ) : 1 / radii d (k+n) ≤ (2 / radii d n) / 2 / 2^k := by
    have hp : 0 < radii d n := by have := radii_large d n; positivity
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by positivity :
      0 < radii d n * (2:ℝ)^k) (radii_mul_pow d n k)
    rw [show (2 / radii d n) / 2 = 1 / radii d n by rw [div_div]; field_simp,
      div_div]
    exact this

  have S := (summable_geometric_two' (2 / radii d n)).of_nonneg_of_le
    (fun k => by have := radii_large d (k+n); positivity) H
  exact ⟨S, (S.tsum_le_tsum H (summable_geometric_two' _)).trans_eq (tsum_geometric_two' _)⟩

private noncomputable def potential (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, huber (radii d k) x

private noncomputable def totalSlope (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, clippedSlope (radii d k) x

private theorem summable_huber (d : ℕ → ℝ) (x : ℝ) :
    Summable (fun k : ℕ => huber (radii d k) x) := by
  have S := (radii_reciprocal d 0).1.mul_left (|x|^2)
  simp only [Nat.add_zero, mul_one_div] at S
  exact S.of_nonneg_of_le
    (fun k => huber_nonneg _ _ (by have := radii_large d k; positivity))
    (fun k => huber_le _ _ (by have := radii_large d k; positivity))

private theorem summable_clippedSlope (d : ℕ → ℝ) (x : ℝ) :
    Summable (fun k : ℕ => clippedSlope (radii d k) x) := by
  have S := (radii_reciprocal d 0).1.mul_left |x|
  simp only [Nat.add_zero, mul_one_div] at S
  exact S.of_norm_bounded (fun k => abs_clippedSlope_le _ _ (by have := radii_large d k; positivity))

private theorem measurable_potential (d : ℕ → ℝ) : Measurable (potential d) := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter ℕ)
    (f := fun n x => ∑ k ∈ Finset.range n, huber (radii d k) x) (g := potential d) ?_ ?_
  · intro n
    apply Finset.measurable_sum
    intro k _
    unfold huber clippedSlope
    fun_prop
  · rw [tendsto_pi_nhds]
    intro x
    exact (summable_huber d x).hasSum.tendsto_sum_nat

private theorem potential_nonneg (d : ℕ → ℝ) (x : ℝ) : 0 ≤ potential d x := by
  exact tsum_nonneg fun k => huber_nonneg _ _ (by have := radii_large d k; positivity)

private theorem potential_ge (d : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    n * |x| - (∑ k ∈ Finset.range n, radii d k / 2) ≤ potential d x := by
  have h := (summable_huber d x).sum_le_tsum (Finset.range n)
    (fun k _ => huber_nonneg _ _ (by have := radii_large d k; positivity))
  apply le_trans _ h
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range n)
      (fun k _ => huber_ge_abs_sub (radii d k) x (by have := radii_large d k; positivity))

private theorem bound_totalSlope (d : ℕ → ℝ) (x : ℝ) (n : ℕ)
    (h : |x| < radii d (n+1) / 2) : |totalSlope d x| ≤ (n:ℝ)+2 := by
  unfold totalSlope
  rw [← (summable_clippedSlope d x).sum_add_tsum_nat_add (n+1)]
  refine (abs_add_le ..).trans ?_
  have hsum : |∑ k ∈ Finset.range (n+1), clippedSlope (radii d k) x| ≤ (n:ℝ)+1 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.range (n+1))
      (fun k _ => abs_clippedSlope (radii d k) x)
  have htail : |∑' k : ℕ, clippedSlope (radii d (k+(n+1))) x| ≤ 1 := by
    have si := (radii_reciprocal d (n+1)).1.mul_left |x|
    have hc (k : ℕ) : ‖clippedSlope (radii d (k+(n+1))) x‖ ≤
        |x| * (1/radii d (k+(n+1))) := by
      simpa only [Real.norm_eq_abs, mul_one_div] using
        abs_clippedSlope_le _ x (by have := radii_large d (k+(n+1)); positivity)
    have hs := si.of_norm_bounded hc
    exact (norm_tsum_le_tsum_norm hs.norm).trans
      ((hs.norm.tsum_le_tsum hc si).trans (by
        rw [tsum_mul_left]
        apply (mul_le_mul_of_nonneg_left (radii_reciprocal d (n+1)).2 (abs_nonneg x)).trans
        have hp : 0 < radii d (n+1) := by have := radii_large d (n+1); positivity
        rw [← mul_div_assoc, div_le_iff₀ hp]
        linarith))
  linarith only [hsum, htail]

/-- The first `n` summands are affine between the two arguments.
Only the tail contributes to the tangent error. -/
private theorem potential_tangent (d : ℕ → ℝ) (x y : ℝ) (n : ℕ)
    (h : ∀ k < n, radii d k + |y| ≤ |x|) :
    0 ≤ potential d (x-y) - potential d x + totalSlope d x*y ∧
    potential d (x-y) - potential d x + totalSlope d x*y ≤ 2*y^2 / radii d n := by
  let f (k : ℕ) := huber (radii d k) (x-y) - huber (radii d k) x + clippedSlope (radii d k) x*y
  have S : Summable f := ((summable_huber d (x-y)).sub (summable_huber d x)).add
    ((summable_clippedSlope d x).mul_right y)
  have E : potential d (x-y) - potential d x + totalSlope d x*y = ∑' k, f k := by
    rw [potential, potential, totalSlope, ← tsum_mul_right,
      ← (summable_huber d (x-y)).tsum_sub (summable_huber d x),
      ← ((summable_huber d (x-y)).sub (summable_huber d x)).tsum_add
        ((summable_clippedSlope d x).mul_right y)]
  have hp (k : ℕ) : 0 < radii d k := by have := radii_large d k; positivity
  have T (k : ℕ) := huber_tangent (radii d k) x y (hp k)
  rw [E]
  refine ⟨tsum_nonneg (fun k => (T k).1), ?_⟩
  have H : (∑ k ∈ Finset.range n, f k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact huber_tangent_eq_zero _ _ _ (hp k) (h k (Finset.mem_range.mp hk))
  rw [← S.sum_add_tsum_nat_add n, H, zero_add]
  have Si := (radii_reciprocal d n).1.mul_left (y^2)
  refine ((summable_nat_add_iff n).mpr S).tsum_le_tsum (fun k => ?_) Si |>.trans ?_
  · simpa only [mul_one_div] using (T (k+n)).2
  rw [tsum_mul_left]
  convert mul_le_mul_of_nonneg_left (radii_reciprocal d n).2 (sq_nonneg y) using 1
  ring

private theorem exists_radius_band (d : ℕ → ℝ) (x : ℝ) :
    ∃ n : ℕ, |x| < radii d (n+1)/2 ∧ (n = 0 ∨ radii d n/2 ≤ |x|) := by
  have H : ∃ n : ℕ, |x| < radii d (n+1)/2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    have H := radii_mul_pow d 0 (n+1)
    rw [Nat.add_zero, pow_succ] at H
    have HM := mul_le_mul_of_nonneg_right (radii_large d 0) (show 0 ≤ (2:ℝ)^n * 2 by positivity)
    linarith only [HM.trans H, hn, (show 0 ≤ (2:ℝ)^n by positivity)]
  refine ⟨Nat.find H, Nat.find_spec H, ?_⟩
  by_cases hn : Nat.find H = 0
  · exact Or.inl hn
  · refine Or.inr (le_of_not_gt ?_)
    intro ht
    have eq : Nat.find H - 1 + 1 = Nat.find H := by omega
    have hbad : |x| < radii d (Nat.find H - 1 + 1)/2 := eq.symm ▸ ht
    have := Nat.find_min H (m := Nat.find H - 1) (by omega)
    exact this hbad

private theorem potential_error (d : ℕ → ℝ) (x y : ℝ) (n : ℕ)
    (h : n = 0 ∨ radii d n / 2 ≤ |x|) :
    0 ≤ 1 - Real.exp (-(potential d (x-y) - potential d x + totalSlope d x*y)) ∧
    1 - Real.exp (-(potential d (x-y) - potential d x + totalSlope d x*y)) ≤
      2*y^2 / radii d n := by
  let u := potential d (x-y) - potential d x + totalSlope d x*y
  have ru := radii_large d n
  have hr : 0 < radii d n := by positivity
  have hu : 0 ≤ u := (potential_tangent d x y 0 (by omega)).1
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  by_cases hy : |y| ≤ radii d n / 4
  · have H (k : ℕ) (hk : k < n) : radii d k + |y| ≤ |x| := by
      rcases n with _ | n
      · omega
      have hb := h.resolve_left (by omega)
      have := radii_mono d (show k ≤ n by omega)
      linarith [radii_step d n]
    have hu' := (potential_tangent d x y n H).2
    exact (by linarith [Real.add_one_le_exp (-u)] : 1 - Real.exp (-u) ≤ u).trans hu'
  · have hyy := mul_le_mul_of_nonneg_left (le_of_not_ge hy) (abs_nonneg y)
    have hyy' := mul_le_mul_of_nonneg_right (le_of_not_ge hy) (show 0 ≤ radii d n/4 by positivity)
    apply (sub_le_self 1 (Real.exp_nonneg _)).trans
    apply (le_div_iff₀ hr).2
    rw [one_mul]
    rw [← sq, sq_abs] at hyy
    nlinarith only [hyy, hyy', mul_nonneg (show 0 ≤ radii d n - 16 by linarith) hr.le]


private theorem integrable_abs_exp_of_decay {k : ℝ → ℝ} (hk : Measurable k)
    (hdec : ∀ s : ℝ, ∃ B > 0, ∀ x : ℝ, |k x| ≤ B * Real.exp (-s * |x|))
    (s : ℝ) (j : ℕ) :
    Integrable (fun x => |k x| * Real.exp (s * |x|) * |x|^j) := by
  obtain ⟨B, hB, hD⟩ := hdec (s+2)
  refine (integrable_exp_neg_abs.const_mul (B * (j.factorial:ℝ))).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) j
  have hp' : |x| ^ j ≤ Real.exp |x| * j.factorial := (div_le_iff₀ (by positivity)).mp hp
  calc
    _ ≤ (B * Real.exp (-(s+2)*|x|)) * Real.exp (s*|x|) * (Real.exp |x| * j.factorial) := by
      gcongr
      exact hD x
    _ = _ := by
      rw [show (B * Real.exp (-(s+2)*|x|)) * Real.exp (s*|x|) * (Real.exp |x| * j.factorial)
        = (B * j.factorial) * (Real.exp (-(s+2)*|x|) * Real.exp (s*|x|) * Real.exp |x|) by ring]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private theorem abs_quarticKernel_decay (s : ℝ) :
    ∃ B > 0, ∀ x : ℝ, |quarticKernel x| ≤ B * Real.exp (-s*|x|) := by
  obtain ⟨B,hB,h⟩ := quarticKernelC_decay s
  exact ⟨B,hB,fun x => (abs_re_le_norm _).trans (h x)⟩

private theorem continuous_quarticKernel : Continuous quarticKernel :=
  continuous_re.comp continuous_quarticKernelC

private theorem integrable_quarticKernel : Integrable quarticKernel := by
  have H := integrable_abs_exp_of_decay continuous_quarticKernel.measurable abs_quarticKernel_decay 0 0
  simpa only [zero_mul, Real.exp_zero, pow_zero, mul_one, ← Real.norm_eq_abs, integrable_norm_iff
    continuous_quarticKernel.aestronglyMeasurable] using H

private noncomputable def smoothDensity (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-potential d x)

private theorem measurable_smoothDensity (d : ℕ → ℝ) : Measurable (smoothDensity d) :=
  (measurable_potential d).neg.exp

private theorem abs_smoothDensity_decay (d : ℕ → ℝ) (s : ℝ) :
    ∃ B > 0, ∀ x : ℝ, |smoothDensity d x| ≤ B * Real.exp (-s*|x|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  let C := ∑ k ∈ Finset.range n, radii d k / 2
  refine ⟨Real.exp C, Real.exp_pos _, fun x => ?_⟩
  rw [smoothDensity, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_right hn.le (abs_nonneg x)
  linarith only [potential_ge d x n, H]

private theorem potential_zero (d : ℕ → ℝ) : potential d 0 = 0 := by
  simp [potential, huber, clippedSlope]

private theorem potential_le_slope (d : ℕ → ℝ) (x : ℝ) :
    potential d x ≤ |totalSlope d x| * |x| := by
  have H := (potential_tangent d x x 0 (by omega)).1
  rw [sub_self, potential_zero] at H
  exact (by linarith only [H] : potential d x ≤ totalSlope d x*x).trans
    (by rw [← abs_mul]; exact le_abs_self _)

open scoped Convolution

private noncomputable def realConv (f g : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ] g

private theorem realConv_apply (f g : ℝ → ℝ) (x : ℝ) :
    realConv f g x = ∫ y, f y * g (x-y) := by
  simp [realConv, convolution_def]

private theorem integrable_realConv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (realConv f g) := hf.integrable_convolution _ hg

/-- A jump density with a slowly varying logarithmic slope makes the quartic kernel convolution
positive. On each band the radii control the tangent error relative to the tilted mass and
make the convolved density dominate the negative part of the quartic kernel. -/
private theorem smooth_quartic :
    ∃ q : ℝ → ℝ, Measurable q ∧ (∀ x, 0 ≤ q x) ∧
      (∀ s : ℝ, ∃ B > 0, ∀ x : ℝ, |q x| ≤ B * Real.exp (-s*|x|)) ∧
      (∀ x, 0 ≤ realConv quarticKernel q x) ∧
      ∀ x, 0 ≤ quarticKernel x + realConv quarticKernel q x := by
  let m (n : ℕ) := Real.exp (-(((n:ℝ)+2)/(2*π))^4)
  have hm (n : ℕ) : 0 < m n := Real.exp_pos _
  let W (n : ℕ) (y : ℝ) := |quarticKernel y| * Real.exp (((n:ℝ)+2)*|y|) * |y|^2
  have WI (n : ℕ) : Integrable (W n) :=
    integrable_abs_exp_of_decay continuous_quarticKernel.measurable
      abs_quarticKernel_decay _ 2
  let J (n : ℕ) := ∫ y, W n y
  choose B hB hDec using fun n : ℕ => abs_quarticKernel_decay ((n:ℝ)+3)
  let d (n : ℕ) := max (4*J n/m n) (2 * Real.log (2 * B n / m n))
  let p := smoothDensity d
  let L := max 1 (2 * B 0 / m 0)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let q (x : ℝ) := L * p x
  refine ⟨q, (measurable_smoothDensity d).const_mul L, (fun x => by
    dsimp [q, p, smoothDensity]; positivity), ?_, ?_⟩
  · intro s
    obtain ⟨C, hC, HC⟩ := abs_smoothDensity_decay d s
    exact ⟨L*C, by positivity, fun x => by
      simpa only [q, p, abs_mul, abs_of_pos hL, mul_assoc] using
        mul_le_mul_of_nonneg_left (HC x) hL.le⟩
  have hconv (x : ℝ) : 0 ≤ realConv quarticKernel q x ∧
      0 ≤ quarticKernel x + realConv quarticKernel q x := by
    obtain ⟨n, hn, hn'⟩ := exists_radius_band d x
    let s := totalSlope d x
    have hs : |s| ≤ (n:ℝ)+2 := bound_totalSlope d x n hn
    have hi : Integrable (fun y => Real.exp (s*y) * quarticKernel y) := by
      have H := (integrable_quarticKernelC_mul_exp s).re
      simpa only [RCLike.re_eq_complex_re, re_ofReal_mul, quarticKernel] using H
    have H0 : m n ≤ (∫ y, Real.exp (s*y) * quarticKernel y) := by
      rw [quarticKernel_laplace, Real.exp_le_exp]
      apply neg_le_neg
      have hp : 0 < 2*π := by positivity
      have A : (|s|/(2*π))^4 ≤ ((((n:ℝ)+2)/(2*π))^4) :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs hp.le) 4
      simpa only [div_pow, pow_abs, abs_of_nonneg (pow_nonneg (abs_nonneg s) 4),
        show |s^4| = s^4 from abs_of_nonneg (by positivity)] using A
    have hq (y : ℝ) : 0 < q y := by dsimp [q, p, smoothDensity]; positivity
    have hqp (y : ℝ) : q y ≤ L := by
      exact mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (potential_nonneg d y)))
    have hh : Integrable (fun y => quarticKernel y * q (x-y)) := by
      apply (integrable_quarticKernel.norm.const_mul L).mono'
        (continuous_quarticKernel.measurable.mul
          ((measurable_smoothDensity d).const_mul L |>.comp (by fun_prop))).aestronglyMeasurable
      filter_upwards with y
      change ‖quarticKernel y * q (x-y)‖ ≤ L * ‖quarticKernel y‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (hq _), mul_comm L]
      exact mul_le_mul_of_nonneg_left (hqp _) (abs_nonneg _)
    have hR : 0 < radii d n := by have := radii_large d n; positivity
    have hb (y : ℝ) :
        |q x * (Real.exp (s*y) * quarticKernel y) - quarticKernel y * q (x-y)| ≤
          (q x * (2 / radii d n)) * W n y := by
      let u := potential d (x-y) - potential d x + s*y
      have E : q (x-y) = q x * Real.exp (s*y) * Real.exp (-u) := by
        dsimp [q, p, smoothDensity]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [u]
        ring
      rw [E, show q x * (Real.exp (s*y) * quarticKernel y) -
        quarticKernel y * (q x * Real.exp (s*y) * Real.exp (-u)) =
          q x * quarticKernel y * Real.exp (s*y) * (1 - Real.exp (-u)) by ring]
      rcases potential_error d x y n hn' with ⟨h0,h1⟩
      change 0 ≤ 1 - Real.exp (-u) at h0
      change 1 - Real.exp (-u) ≤ _ at h1
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hq x),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg h0]
      calc
        _ ≤ q x * |quarticKernel y| * Real.exp (s*y) * (2*y^2/radii d n) := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg (hq x).le (abs_nonneg _)) (Real.exp_nonneg _))
        _ ≤ q x * |quarticKernel y| * Real.exp (((n:ℝ)+2)*|y|) * (2*y^2/radii d n) := by
          have ht : s*y ≤ ((n:ℝ)+2)*|y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht)
              (mul_nonneg (hq x).le (abs_nonneg _))) (by positivity)
        _ = _ := by dsimp [W]; rw [sq_abs]; ring
    have hErr : q x * (∫ y, Real.exp (s*y) * quarticKernel y) - realConv quarticKernel q x ≤
        (q x * (2 / radii d n))*J n := by
      rw [realConv_apply, ← integral_const_mul, ← integral_sub (hi.const_mul _) hh,
        ← integral_const_mul]
      exact integral_mono ((hi.const_mul _).sub hh) ((WI n).const_mul _) fun y =>
        (le_abs_self _).trans (hb y)
    have hJ' : (2 / radii d n) * J n ≤ m n / 2 := by
      have H : 4*J n/m n ≤ radii d n := (le_max_left _ _).trans (le_radii d n)
      have H' := (div_le_iff₀ (hm n)).mp H
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      nlinarith only [H']
    have hLower : q x * (m n / 2) ≤ realConv quarticKernel q x := by
      have hA := mul_le_mul_of_nonneg_left H0 (hq x).le
      have hC := mul_le_mul_of_nonneg_left hJ' (hq x).le
      linarith only [hErr, hA, hC, show q x * ((2 / radii d n) * J n) =
        q x * (2 / radii d n) * J n by ring]
    have hK : |quarticKernel x| ≤ q x * (m n / 2) := by
      have H : potential d x ≤ ((n:ℝ)+2)*|x| :=
        (potential_le_slope d x).trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      have HD : |quarticKernel x| ≤ (B n * Real.exp (-|x|)) * p x := by
        refine (hDec n x).trans ?_
        dsimp [p, smoothDensity]
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hB n).le
        linarith only [H]
      have HS : B n * Real.exp (-|x|) ≤ L * (m n / 2) := by
        rcases hn' with rfl | hh
        · calc
            _ ≤ B 0 := mul_le_of_le_one_right (hB 0).le
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))
            _ ≤ _ := by
              have HE : 2 * B 0 / m 0 ≤ L := le_max_right _ _
              have H' := (div_le_iff₀ (hm 0)).mp HE
              linarith only [H']
        have hbr : 2 * Real.log (2 * B n / m n) ≤ radii d n :=
          (le_max_right _ _).trans (le_radii d n)
        have hlog : Real.log (2 * B n / m n) ≤ |x| := by linarith
        have HE := Real.exp_le_exp.mpr (neg_le_neg hlog)
        rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos (mul_pos (by norm_num) (hB n)) (hm n))] at HE
        calc
          _ ≤ B n * (2 * B n / m n)⁻¹ := mul_le_mul_of_nonneg_left HE (hB n).le
          _ = m n/2 := by field_simp [(hB n).ne']
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
      exact HD.trans (by
        dsimp [q]
        rw [mul_right_comm L]
        exact mul_le_mul_of_nonneg_right HS (Real.exp_nonneg _))
    exact ⟨(mul_nonneg (hq x).le (by positivity)).trans hLower,
      by linarith only [hLower, hK, neg_le_abs (quarticKernel x)]⟩
  exact ⟨fun x => (hconv x).1, fun x => (hconv x).2⟩


open scoped ENNReal
open ProbabilityTheory

private noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

private theorem finite_densityMeasure {f : ℝ → ℝ} (hf : Integrable f) :
    IsFiniteMeasure (densityMeasure f) := by
  refine ⟨?_⟩
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using hf.lintegral_lt_top

private theorem density_integral {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hn : ∀ x, 0 ≤ f x) (g : ℝ → ℂ) :
    (∫ x, g x ∂densityMeasure f) = ∫ x, (f x : ℂ) * g x := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul]

private theorem charFun_density (f : ℝ → ℝ) (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (t : ℝ) : charFun (densityMeasure f) t =
      𝓕 (fun x => (f x : ℂ)) (-t/(2*π)) := by
  rw [charFun_apply_real, density_integral hf.aemeasurable hn,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem fourier_realConv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    𝓕 (fun x => (realConv f g x : ℂ)) t =
      𝓕 (fun x => (f x : ℂ)) t * 𝓕 (fun x => (g x : ℂ)) t := by
  have E : (fun x => (realConv f g x : ℂ)) =
      (fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (g x : ℂ)) := by
    funext x
    rw [realConv_apply, ← integral_complex_ofReal, convolution_def]
    simp [ofReal_mul]
  rw [E]
  exact Real.fourier_mul_convolution_eq hf.ofReal hg.ofReal t

private theorem integrable_fourier_weight {f : ℝ → ℂ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (↑(-2*π*x*t)*I) * f x) := by
  refine hf.norm.mono' ((by fun_prop : Continuous (fun x : ℝ =>
    Complex.exp (↑(-2*π*x*t)*I))).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    zero_mul, sub_zero, Real.exp_zero, one_mul, le_refl]

private theorem fourier_add_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (t : ℝ) :
    𝓕 (fun x => f x + g x) t = 𝓕 f t + 𝓕 g t := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_add]
  exact integral_add (integrable_fourier_weight hf t) (integrable_fourier_weight hg t)

private theorem fourier_quarticKernel (t : ℝ) :
    𝓕 (fun x => (quarticKernel x : ℂ)) t = quartic t := by
  have E : (fun x => (quarticKernel x : ℂ)) = quarticKernelC :=
    funext quarticKernelC_real
  rw [E, quarticKernelC, ← neg_neg t, ← fourierInv_eq_fourier_neg]
  have H := congrFun ((continuous_shiftedQuartic 0).fourierInv_fourier_eq
    (integrable_shiftedQuartic 0) (integrable_fourier_shiftedQuartic 0)) (-t)
  rw [H]
  simp only [shiftedQuartic, ofReal_neg, ofReal_zero, zero_mul, add_zero, quartic]
  congr 1
  ring

private theorem integrable_density_exp {q : ℝ → ℝ} (hm : Measurable q)
    (hn : ∀ x, 0 ≤ q x)
    (hd : ∀ s : ℝ, ∃ B > 0, ∀ x, |q x| ≤ B * Real.exp (-s * |x|))
    (s : ℝ) : Integrable (fun x : ℝ => Real.exp (s*x)) (densityMeasure q) := by
  apply (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).2
  have H := integrable_abs_exp_of_decay hm hd |s| 0
  refine H.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, pow_zero, mul_one]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : s*x ≤ |s| * |x| := (le_abs_self _).trans_eq (abs_mul _ _)
  gcongr

private theorem charFun_of_finite_integral (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((t:ℂ)*x*I)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_exp, mul_re]

private theorem charFun_add_finite (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (t : ℝ) : charFun (μ + ν) t = charFun μ t + charFun ν t := by
  simp_rw [charFun_apply_real]
  exact integral_add_measure (charFun_of_finite_integral μ t) (charFun_of_finite_integral ν t)

private theorem charFun_smul_ennreal (μ : Measure ℝ) (c : ℝ≥0∞) (t : ℝ) :
    charFun (c • μ) t = (c.toReal : ℂ) * charFun μ t := by
  simp only [charFun_apply_real, integral_smul_measure, Complex.real_smul]

private theorem measure_conv_univ (μ ν : Measure ℝ) [SFinite ν] :
    (μ.conv ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp [← Set.univ_prod_univ, Measure.prod_prod]

private theorem convPow_univ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    convPow μ n Set.univ = μ Set.univ ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih => rw [convPow, measure_conv_univ, ih, pow_succ]

/-- The convolution exponential after removing its terms of degree zero and one and
factoring out one convolution with the jump measure. -/
private noncomputable def poissonTail (ρ : Measure ℝ) : Measure ℝ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal ((1:ℝ) / (n+2).factorial) • convPow ρ (n+1))

private theorem finite_poissonTail (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (poissonTail ρ) := by
  let m := ρ.real Set.univ
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hM : ρ Set.univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal
    (measure_lt_top ρ Set.univ).ne).symm
  have hterm (n : ℕ) : 0 ≤ m^(n+1) / (n+2).factorial := by positivity
  have S : Summable (fun n : ℕ => m^(n+1) / ((n+2).factorial:ℝ)) := by
    refine Summable.of_nonneg_of_le hterm (fun n => ?_)
      (((summable_nat_add_iff 1).2 (NormedSpace.expSeries_div_hasSum_exp m).summable))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega : n+1 ≤ n+2)
  refine ⟨?_⟩
  rw [poissonTail, Measure.sum_apply _ MeasurableSet.univ]
  have E (n : ℕ) :
      (ENNReal.ofReal ((1:ℝ) / (n+2).factorial) • convPow ρ (n+1)) Set.univ =
        ENNReal.ofReal (m^(n+1) / ((n+2).factorial:ℝ)) := by
    rw [Measure.smul_apply, smul_eq_mul, convPow_univ, hM, ← ENNReal.ofReal_pow hm,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  simp_rw [E]
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm S]
  exact ENNReal.ofReal_lt_top

private theorem charFun_poissonTail (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t : ℝ) :
    charFun (poissonTail ρ) t =
      ∑' n : ℕ, (charFun ρ t)^(n+1) / ((n+2).factorial : ℂ) := by
  let := finite_poissonTail ρ
  have hi := charFun_of_finite_integral (poissonTail ρ) t
  rw [charFun_apply_real, poissonTail, integral_sum_measure hi]
  apply tsum_congr
  intro n
  rw [← charFun_apply_real, charFun_smul_ennreal, ENNReal.toReal_ofReal (by positivity),
    charFun_convPow, ofReal_div, ofReal_one, ofReal_natCast, one_div_mul_eq_div]

private theorem exp_split (z : ℂ) :
    1 + z + z * (∑' n : ℕ, z^(n+1) / ((n+2).factorial : ℂ)) = Complex.exp z := by
  have H := NormedSpace.expSeries_div_hasSum_exp z
  rw [Complex.exp_eq_exp_ℂ, ← H.tsum_eq, ← H.summable.sum_add_tsum_nat_add 2, ← tsum_mul_left]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
  norm_num
  congr 1
  funext n
  rw [← mul_div_assoc, ← pow_succ']

private theorem counterexample :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧ ∀ t : ℝ, F t = charFun μ t) ∧
        ∀ t : ℝ, ‖charFun μ t‖ ≤ Real.exp (-(1/(2*π)^4) * t^4) := by
  obtain ⟨q,hqm,hq,hd,hpq,hkq⟩ := smooth_quartic
  have hqi : Integrable q := by
    have H := integrable_abs_exp_of_decay hqm hd 0 0
    simpa only [zero_mul, Real.exp_zero, pow_zero, mul_one, ← Real.norm_eq_abs,
      integrable_norm_iff hqm.aestronglyMeasurable] using H
  let ρ := densityMeasure q
  let : IsFiniteMeasure ρ := finite_densityMeasure hqi
  let p := realConv quarticKernel q
  have hpi : Integrable p := integrable_realConv integrable_quarticKernel hqi
  let k₁ := densityMeasure (fun x => quarticKernel x + p x)
  let k₂ := densityMeasure p
  let : IsFiniteMeasure k₁ := finite_densityMeasure (integrable_quarticKernel.add hpi)
  let : IsFiniteMeasure k₂ := finite_densityMeasure hpi
  let : IsFiniteMeasure (poissonTail ρ) := finite_poissonTail ρ
  let m := ρ.real Set.univ
  let μ : Measure ℝ := ENNReal.ofReal (Real.exp (-m)) • (k₁ + k₂.conv (poissonTail ρ))
  have hEven (x : ℝ) : quartic (-x : ℝ) = quartic x := by
    simp only [ofReal_neg, quartic]
    congr 1
    ring
  have hformula (t : ℝ) :
      charFun μ t = quartic (t/(2*π) : ℝ) * Complex.exp (charFun ρ t - (m:ℂ)) := by
    have H₂ : charFun k₂ t = quartic (t/(2*π) : ℝ) * charFun ρ t := by
      dsimp only [k₂]
      rw [charFun_density _ hpi hpq, fourier_realConv integrable_quarticKernel hqi,
        fourier_quarticKernel]
      dsimp only [ρ]
      rw [charFun_density _ hqi hq]
      rw [neg_div, hEven]
    have H₁ : charFun k₁ t = quartic (t/(2*π) : ℝ) + charFun k₂ t := by
      change charFun (densityMeasure (quarticKernel + p)) t = _
      rw [charFun_density _ (integrable_quarticKernel.add hpi) hkq]
      simp only [Pi.add_apply, ofReal_add]
      refine (fourier_add_integrable integrable_quarticKernel.ofReal hpi.ofReal
        (-t / (2 * π))).trans ?_
      change 𝓕 (fun x => (quarticKernel x : ℂ)) (-t / (2*π)) +
        𝓕 (fun x => (p x : ℂ)) (-t / (2*π)) = _
      rw [fourier_quarticKernel]
      dsimp only [k₂]
      rw [charFun_density _ hpi hpq]
      rw [neg_div, hEven]
    dsimp only [μ]
    rw [charFun_smul_ennreal, ENNReal.toReal_ofReal (Real.exp_nonneg _), charFun_add_finite,
      charFun_conv, H₁, H₂, charFun_poissonTail]
    rw [show ∀ a b c : ℂ, a + a*b + a*b*c = a*(1+b+b*c) by intros; ring,
      exp_split, sub_eq_add_neg, Complex.exp_add, ofReal_exp, ofReal_neg]
    ring
  have hm : charFun μ 0 = 1 := by simp [hformula, quartic, m]
  have hμ : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    rw [charFun_zero] at hm
    exact_mod_cast hm

  let G (z : ℂ) := complexMGF id ρ (z*I)
  have hG : Differentiable ℂ G := by
    have hM : integrableExpSet id ρ = Set.univ :=
      Set.eq_univ_of_forall (fun s => integrable_density_exp hqm hq hd s)
    have hE : Differentiable ℂ (complexMGF id ρ) := by
      intro z
      exact (hasDerivAt_complexMGF (by simp [hM])).differentiableAt
    exact hE.comp (by fun_prop)
  have hGreal (t : ℝ) : G t = charFun ρ t := by
    dsimp only [G]
    rw [complexMGF, charFun_apply_real]
    congr with x
    dsimp
    congr 1
    ring
  let F (z : ℂ) := quartic (z/(2*π)) * Complex.exp (G z - (m:ℂ))
  refine ⟨μ, hμ, ⟨F, ?_, ?_, ?_⟩, ?_⟩
  · have hQ : Differentiable ℂ (fun z : ℂ => quartic (z/(2*π))) := by
      unfold quartic
      fun_prop
    exact hQ.mul (hG.sub (differentiable_const _)).cexp
  · intro z
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  · intro t
    dsimp only [F]
    rw [hGreal, hformula]
    push_cast
    rfl
  · intro t
    rw [hformula, norm_mul, norm_exp, quartic, norm_exp]
    have H : (charFun ρ t).re ≤ m := (re_le_norm _).trans (norm_charFun_le t)
    apply (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by
      simp only [sub_re, ofReal_re]; linarith only [H]))).trans_eq
    congr 1
    rw [← ofReal_pow, ← ofReal_neg, ofReal_re, div_pow]
    ring

end OMA.Mo498443

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498443.main) := by
  intro h
  obtain ⟨μ, hμ, he, hf⟩ := Mo498443.counterexample
  let := hμ
  exact Mo498443.not_quasi_of_fast_decay _ (by positivity : 0 < 1 / (2 * Real.pi)^4) hf (h μ he)
