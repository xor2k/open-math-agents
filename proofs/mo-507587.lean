import OMAStatements.S_mo_507587

open MeasureTheory
open scoped FourierTransform ContDiff RealInnerProductSpace

namespace OMA.S_mo_507587

private noncomputable def wave (u x : Plane) : ℝ :=
  Real.cos (2 * Real.pi * ⟪x, u⟫)

private def cosineSpan (r : ℝ) : Submodule ℝ (Plane → ℝ) :=
  Submodule.span ℝ (wave '' Metric.closedBall 0 r)

private lemma wave_mem {r : ℝ} {u : Plane} (hu : ‖u‖ ≤ r) :
    wave u ∈ cosineSpan r :=
  Submodule.subset_span ⟨u, by simpa [Metric.mem_closedBall] using hu, rfl⟩

private lemma one_mem {r : ℝ} (hr : 0 ≤ r) : (1 : Plane → ℝ) ∈ cosineSpan r := by
  have hh : wave 0 = (1 : Plane → ℝ) := by
    funext x
    simp [wave]
  rw [← hh]
  exact wave_mem (by simpa using hr)

private lemma wave_mul_wave (u v : Plane) :
    wave u * wave v = (1 / 2 : ℝ) • (wave (u + v) + wave (u - v)) := by
  funext x
  simp only [wave, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    inner_add_right, inner_sub_right, mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  ring

private lemma mul_mem {r s : ℝ} {f g : Plane → ℝ}
    (hf : f ∈ cosineSpan r) (hg : g ∈ cosineSpan s) :
    f * g ∈ cosineSpan (r + s) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, rfl⟩ := hf
    have hu' : ‖u‖ ≤ r := by simpa [Metric.mem_closedBall] using hu
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨v, hv, rfl⟩ := hg
      have hv' : ‖v‖ ≤ s := by simpa [Metric.mem_closedBall] using hv
      rw [wave_mul_wave]
      apply Submodule.smul_mem
      exact Submodule.add_mem _
        (wave_mem ((norm_add_le _ _).trans (add_le_add hu' hv')))
        (wave_mem ((norm_sub_le _ _).trans (add_le_add hu' hv')))
    | zero => simpa only [mul_zero] using (cosineSpan (r+s)).zero_mem
    | add g h _ _ hg hh => simpa only [mul_add] using (cosineSpan (r+s)).add_mem hg hh
    | smul a g _ hg => simpa only [mul_smul_comm] using (cosineSpan (r+s)).smul_mem a hg
  | zero => simpa only [zero_mul] using (cosineSpan (r+s)).zero_mem
  | add f h _ _ hf hh => simpa only [add_mul] using (cosineSpan (r+s)).add_mem hf hh
  | smul a f _ hf => simpa only [smul_mul_assoc] using (cosineSpan (r+s)).smul_mem a hf

-- adapted from `integrable_fourier_schwartz` in proofs/wp-bochner-riesz-conjecture.R1.H3.lean
private lemma integrable_fourier_schwartz (test : SchwartzMap Plane ℂ) :
    Integrable (𝓕 (test : Plane → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 test : SchwartzMap Plane ℂ).integrable

private lemma integral_wave (test : SchwartzMap Plane ℂ) (u : Plane) :
    (∫ x : Plane, (wave u x : ℂ) * (𝓕 test) x) =
      (test u + test (-u)) / 2 := by
  let e (v x : Plane) : ℂ := Complex.exp (↑(2 * Real.pi * ⟪x, v⟫) * Complex.I)
  have hi (v : Plane) : Integrable (fun x => e v x * (𝓕 test) x) := by
    apply (integrable_fourier_schwartz test).bdd_mul (c := 1)
    · dsimp [e]
      exact (by fun_prop : Continuous (fun x : Plane =>
        Complex.exp (↑(2 * Real.pi * ⟪x, v⟫) * Complex.I))).aestronglyMeasurable
    · exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have he (v : Plane) : (∫ x : Plane, e v x * (𝓕 test) x) = test v := by
    have h := congrArg (fun T : SchwartzMap Plane ℂ => T v)
      (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap Plane ℂ) test)
    change (𝓕⁻ (𝓕 test : SchwartzMap Plane ℂ)) v = test v at h
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
    simpa only [smul_eq_mul, e] using h
  calc
    _ = ∫ x : Plane, (e u x * (𝓕 test) x + e (-u) x * (𝓕 test) x) / 2 := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [wave, Complex.ofReal_cos, Complex.cos, e, inner_neg_right,
        mul_neg, Complex.ofReal_neg]
      ring
    _ = _ := by rw [integral_div, integral_add (hi u) (hi (-u)), he, he]

private lemma frequency_of_mem {r : ℝ} {f : Plane → ℝ} (hf : f ∈ cosineSpan r) :
    frequencyBall f r := by
  intro test _ htest
  have h (f : Plane → ℝ) (hf : f ∈ cosineSpan r) :
      Integrable (fun x : Plane => (f x : ℂ) * (𝓕 test) x) ∧
        (∫ x : Plane, (f x : ℂ) * (𝓕 test) x) = 0 := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨u, hu, rfl⟩ := hf
      constructor
      · apply (integrable_fourier_schwartz test).bdd_mul (c := 1)
        · exact (by fun_prop (disch := assumption) : Continuous (fun x : Plane =>
            (Real.cos (2 * Real.pi * ⟪x, u⟫) : ℂ))).aestronglyMeasurable
        · exact ae_of_all _ fun x => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact Real.abs_cos_le_one _
      · rw [integral_wave]
        have hzero (v : Plane) (hv : v ∈ Metric.closedBall (0 : Plane) r) : test v = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hh => Set.disjoint_left.mp htest hh hv)
        have hneg : -u ∈ Metric.closedBall (0 : Plane) r := by
          simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hu
        rw [hzero _ hu, hzero _ hneg, add_zero, zero_div]
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
      exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩
    | smul a f _ hf =>
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
      exact ⟨hf.1.const_mul _, by rw [integral_const_mul, hf.2, mul_zero]⟩
  exact (h f hf).2

private noncomputable def weight (i : Fin 2) (x : Plane) : ℝ :=
  (1 - wave (EuclideanSpace.single i 2) x) / 2

private noncomputable def carrier (i : Fin 2) (x : Plane) : ℝ :=
  wave (EuclideanSpace.single i 11) x

/-- Complementary weights bound the sum by one and leave one carrier active
on the horizontal axis at the point of maximal slope. -/
private noncomputable def counterexample (x : Plane) : ℝ :=
  weight 0 x * (1 - weight 1 x) * carrier 0 x +
  weight 1 x * (1 - weight 0 x) * carrier 1 x

private lemma counterexample_mem : counterexample ∈ cosineSpan 15 := by
  have hw (i : Fin 2) : weight i ∈ cosineSpan 2 := by
    have h : weight i =
      (1 / 2 : ℝ) • ((1 : Plane → ℝ) - wave (EuclideanSpace.single i 2)) := by
      funext x
      simp [weight, div_eq_mul_inv, mul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (one_mem (by norm_num))
      (wave_mem (by norm_num [PiLp.norm_single])))
  have hn (i : Fin 2) : 1 - weight i ∈ cosineSpan 2 :=
    Submodule.sub_mem _ (one_mem (by norm_num)) (hw i)
  have hc (i : Fin 2) : carrier i ∈ cosineSpan 11 :=
    wave_mem (by norm_num [PiLp.norm_single])
  have hm (i j : Fin 2) :
      weight i * (1 - weight j) * carrier i ∈ cosineSpan 15 := by
    convert mul_mem (mul_mem (hw i) (hn j)) (hc i) using 1
    norm_num
  exact Submodule.add_mem _ (hm 0 1) (hm 1 0)

private lemma wave_single (i : Fin 2) (a : ℝ) (x : Plane) :
    wave (EuclideanSpace.single i a) x = Real.cos (2 * Real.pi * a * x.ofLp i) := by
  simp [wave, EuclideanSpace.inner_single_right, mul_assoc]

private lemma counterexample_smooth : ContDiff ℝ ∞ counterexample := by
  have h (i : Fin 2) (a : ℝ) : ContDiff ℝ ∞ (wave (EuclideanSpace.single i a)) := by
    have he : wave (EuclideanSpace.single i a) =
        (fun x : Plane => Real.cos (2 * Real.pi * a * EuclideanSpace.proj i x)) :=
      funext (wave_single i a)
    rw [he]
    have hp : ContDiff ℝ ∞ (fun x : Plane => EuclideanSpace.proj i x) :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
    have hc : ContDiff ℝ ∞ (fun _ : Plane => 2 * Real.pi * a) := contDiff_const
    exact (hc.mul hp).cos
  unfold counterexample weight carrier
  fun_prop

private lemma counterexample_symmetric : squareSymmetric counterexample := by
  constructor
  · intro x y
    simp [counterexample, weight, carrier, wave_single, Real.cos_neg]
  · intro x y
    simp [counterexample, weight, carrier, wave_single, add_comm]

private lemma counterexample_bound (x : Plane) : |counterexample x| ≤ 1 := by
  have hw (i : Fin 2) : 0 ≤ weight i x ∧ weight i x ≤ 1 := by
    unfold weight wave
    constructor <;> linarith [Real.cos_le_one (2 * Real.pi * ⟪x, EuclideanSpace.single i 2⟫),
      Real.neg_one_le_cos (2 * Real.pi * ⟪x, EuclideanSpace.single i 2⟫)]
  have hc (i : Fin 2) : |carrier i x| ≤ 1 := Real.abs_cos_le_one _
  calc
    |counterexample x| ≤
        |weight 0 x * (1 - weight 1 x) * carrier 0 x| +
        |weight 1 x * (1 - weight 0 x) * carrier 1 x| := abs_add_le _ _
    _ ≤ weight 0 x * (1 - weight 1 x) + weight 1 x * (1 - weight 0 x) := by
      simp only [abs_mul, abs_of_nonneg (hw _).1, abs_of_nonneg (sub_nonneg.mpr (hw _).2)]
      exact add_le_add
        (mul_le_of_le_one_right (mul_nonneg (hw _).1 (sub_nonneg.mpr (hw _).2)) (hc _))
        (mul_le_of_le_one_right (mul_nonneg (hw _).1 (sub_nonneg.mpr (hw _).2)) (hc _))
    _ ≤ 1 := by
      nlinarith [mul_nonneg (hw 0).1 (hw 1).1,
        mul_nonneg (sub_nonneg.mpr (hw 0).2) (sub_nonneg.mpr (hw 1).2)]

private lemma counterexample_deriv :
    fderiv ℝ counterexample (EuclideanSpace.single 0 (1/4)) (EuclideanSpace.single 0 1)
      = 22 * Real.pi := by
  let a : ℝ := 1 / 4
  let v : Plane := EuclideanSpace.single 0 1
  let L : ℝ → Plane := fun t => t • v
  have hL (t : ℝ) : L t = EuclideanSpace.single 0 t := by
    ext i
    simp only [L, v, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split <;> simp
  have hline : counterexample ∘ L =
      fun t : ℝ =>
        ((1 - Real.cos (2 * Real.pi * 2 * t)) / 2) *
          Real.cos (2 * Real.pi * 11 * t) := by
    funext t
    simp [Function.comp_apply, hL, counterexample, weight, carrier, wave_single]
  have hdiff := (counterexample_smooth.differentiable (by simp)).differentiableAt
    (x := L a)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt a
    (show HasDerivAt L v a by simpa [L] using (hasDerivAt_id a).smul_const v)
  have hweight := (((hasDerivAt_id a).const_mul (2 * Real.pi * 2)).cos.const_sub 1).div_const 2
  have hcarrier := ((hasDerivAt_id a).const_mul (2 * Real.pi * 11)).cos
  have h₂ : 2 * Real.pi * 2 * a = Real.pi := by dsimp [a]; ring
  have h₁₁ : 2 * Real.pi * 11 * a = -(Real.pi / 2) + (3 : ℕ) * (2 * Real.pi) := by
    dsimp [a]
    ring
  have hderiv : HasDerivAt (counterexample ∘ L) (22 * Real.pi) a := by
    rw [hline]
    have hsin : Real.sin (2 * Real.pi * 11 * a) = -1 := by
      rw [h₁₁, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hw : HasDerivAt (fun t : ℝ => (1 - Real.cos (2 * Real.pi * 2 * t)) / 2) 0 a := by
      simpa [h₂, Real.sin_pi] using hweight
    have hc : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * 11 * t))
        (22 * Real.pi) a := by
      have h' : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * 11 * t))
          (-Real.sin (2 * Real.pi * 11 * a) * (2 * Real.pi * 11)) a := by
        simpa only [id_eq, mul_one] using hcarrier
      rw [hsin] at h'
      convert h' using 1
      ring
    have h' := hw.mul hc
    change HasDerivAt _ (0 * Real.cos (2 * Real.pi * 11 * a) +
      ((1 - Real.cos (2 * Real.pi * 2 * a)) / 2) * (22 * Real.pi)) a at h'
    rw [h₂, Real.cos_pi] at h'
    norm_num at h'
    exact h'
  have h := hcomp.deriv.symm.trans hderiv.deriv
  exact (congrArg (fun p : Plane => fderiv ℝ counterexample p v) (hL a)).symm.trans h

end OMA.S_mo_507587

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507587.main) := by
  open OMA.S_mo_507587 in
  intro h
  have hh := h 15 1 counterexample (by norm_num) (by norm_num)
    counterexample_smooth counterexample_symmetric (frequency_of_mem counterexample_mem)
    counterexample_bound (EuclideanSpace.single 0 (1/4)) 0
  rw [counterexample_deriv, abs_of_nonneg (by positivity : 0 ≤ 22 * Real.pi), mul_one] at hh
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hroot : Real.sqrt 2 < 22 / 15 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 22 / 15)]
  nlinarith [mul_pos (sub_pos.mpr hroot) Real.pi_pos]
