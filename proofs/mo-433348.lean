import OMAStatements.S_mo_433348
open OMA.S_mo_433348
open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped NNReal ENNReal

namespace OMA.Mo433348

noncomputable def point (x : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac x, inferInstance⟩

noncomputable def rate (n : ℕ) : ℝ≥0 := (n + 1 : ℕ)

noncomputable def poissonLaw (r : ℝ≥0) : ProbabilityMeasure ℕ :=
  ⟨poissonMeasure r, inferInstance⟩

noncomputable def scaledPoisson (r : ℝ≥0) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (Ω' := ℝ) (poissonLaw r)
    (f := fun k : ℕ => (k : ℝ) / (r : ℝ))
    ((by fun_prop : Measurable (fun k : ℕ => (k : ℝ) / (r : ℝ))).aemeasurable)

lemma char_point (x z : ℝ) :
    charFun (point x : Measure ℝ) z = cexp ((z : ℂ) * (x : ℂ) * I) := by
  change charFun (Measure.dirac x) z = _
  rw [charFun_dirac, Real.inner_apply, Complex.ofReal_mul, mul_comm (x : ℂ)]

lemma char_scaledPoisson (r : ℝ≥0) (z : ℝ) :
    charFun (scaledPoisson r : Measure ℝ) z =
      cexp ((r : ℂ) * (cexp ((z : ℂ) * ((r : ℂ)⁻¹) * I) - 1)) := by
  let w : ℂ := (z : ℂ) * ((r : ℂ)⁻¹) * I
  change charFun (scaledPoisson r : Measure ℝ) z = cexp ((r : ℂ) * (cexp w - 1))
  rw [charFun_apply_real]
  unfold scaledPoisson
  rw [ProbabilityMeasure.toMeasure_map, integral_map]
  · change (∫ k : ℕ, cexp ((z : ℂ) * (↑((k : ℝ) / (r : ℝ)) : ℂ) * I)
        ∂poissonMeasure r) = _
    rw [integral_poissonMeasure]
    have hterm (k : ℕ) :
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) •
          cexp ((z : ℂ) * ((↑((k : ℝ) / (r : ℝ))) : ℂ) * I) =
          cexp (-(r : ℂ)) * ((k.factorial : ℂ)⁻¹ * ((r : ℂ) * cexp w) ^ k) := by
      have hw : (z : ℂ) * ((↑((k : ℝ) / (r : ℝ))) : ℂ) * I = (k : ℂ) * w := by
        push_cast
        simp only [w, div_eq_mul_inv]
        ring
      rw [hw, Complex.exp_nat_mul, Complex.real_smul, mul_pow]
      push_cast
      ring
    simp_rw [hterm]
    rw [tsum_mul_left]
    have hs (x : ℂ) : (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * x ^ k) = cexp x := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
      simp only [smul_eq_mul]
    rw [hs, ← Complex.exp_add]
    congr 1
    ring
  all_goals
    first | exact Measurable.aemeasurable (by fun_prop) |
      exact Continuous.aestronglyMeasurable (by fun_prop)

lemma scaledPoisson_compound (r : ℝ≥0) :
    IsCompoundPoisson (scaledPoisson r : Measure ℝ) := by
  refine ⟨r, Measure.dirac ((r : ℝ)⁻¹), inferInstance, ?_⟩
  intro z
  rw [char_scaledPoisson, integral_dirac]
  · push_cast
    rfl

lemma point_one_not_compound : ¬ IsCompoundPoisson (point 1 : Measure ℝ) := by
  rintro ⟨r, η, hη, h⟩
  have hh := h Real.pi
  rw [char_point, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I] at hh
  have hi : Integrable (fun x : ℝ => cexp ((Real.pi : ℂ) * (x : ℂ) * I)) η := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    exact ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [integral_sub hi (integrable_const _), ← charFun_apply_real] at hh
  simp [integral_const, Measure.real] at hh
  by_cases hr : r = 0
  · simp [hr] at hh
    exact (by norm_num : (-1 : ℂ) ≠ 1) hh
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hn := congrArg norm hh
  rw [norm_neg, norm_one, Complex.norm_exp] at hn
  have hz : ((r : ℂ) * (charFun η Real.pi - 1)).re = 0 :=
    Real.exp_injective (by simpa using hn.symm)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re, Complex.one_re] at hz
  have hre : (charFun η Real.pi).re = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hr')
  have hb := norm_charFun_le_one (μ := η) Real.pi
  have hn0 := norm_nonneg (charFun η Real.pi)
  have hs := Complex.sq_norm (charFun η Real.pi)
  rw [Complex.normSq_apply, hre] at hs
  have him : (charFun η Real.pi).im = 0 := by nlinarith
  have he : charFun η Real.pi = 1 := Complex.ext hre him
  simp [he] at hh
  exact (by norm_num : (-1 : ℂ) ≠ 1) hh

lemma rate_coe (n : ℕ) : (rate n : ℝ) = (n : ℝ) + 1 := by
  simp [rate]

lemma scaledPoisson_tendsto :
    Tendsto (fun n => scaledPoisson (rate n)) atTop (𝓝 (point 1)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro z
  simp only [char_scaledPoisson, char_point, Complex.ofReal_one, mul_one]
  by_cases hz : z = 0
  · subst z
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  let u (n : ℕ) : ℂ := (z : ℂ) * ((rate n : ℂ)⁻¹) * I
  have hr (n : ℕ) : (rate n : ℂ) ≠ 0 := by
    have hr' : (rate n : ℝ) ≠ 0 := by
      rw [rate_coe]
      positivity
    exact_mod_cast hr'
  have hu (n : ℕ) : u n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hz) (inv_ne_zero (hr n))) Complex.I_ne_zero
  have htop : Tendsto (fun n => (rate n : ℝ)) atTop atTop := by
    simpa only [rate_coe] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun n => ((rate n : ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp htop))
  have hzero : Tendsto u atTop (𝓝 0) := by
    simpa only [u, mul_zero, zero_mul] using ((hinv.const_mul (z : ℂ)).mul_const I)
  have hwithin : Tendsto u atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hzero (Eventually.of_forall hu)
  have hder := ((Complex.hasDerivAt_exp 0).tendsto_slope).comp hwithin
  simp only [Function.comp_def, slope_def_field, sub_zero, Complex.exp_zero] at hder
  apply (Complex.continuous_exp.tendsto _).comp
  have hscaled := hder.const_mul ((z : ℂ) * I)
  rw [mul_one] at hscaled
  refine hscaled.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [u]
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  field_simp [hr n, hz', Complex.I_ne_zero]

end OMA.Mo433348

open OMA.Mo433348

theorem OMA.solution : type_of% @OMA.S_mo_433348.main := by
  exact ⟨fun n => scaledPoisson (rate n), point 1,
    fun n => scaledPoisson_compound (rate n), scaledPoisson_tendsto, point_one_not_compound⟩
