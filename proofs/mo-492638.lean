import OMAStatements.S_mo_492638

/-!
The norm is the supremum of `‖f x‖ / (1 + (x * sin x)^2)`. Dividing by the weight
realizes the completion as a closed subspace of `C₀(ℝ, ℂ)`. Multiplying by the
weight gives a tempered distribution, and the values at integer multiples of
`π` rule out every exponential.
-/

namespace OMA.Mo492638Proof

open Filter MeasureTheory SchwartzMap Set
open scoped ENNReal Topology ZeroAtInfty

noncomputable section

private def realWeight (x : ℝ) : ℝ := 1 + (x * Real.sin x) ^ 2

private def weight (x : ℝ) : ℂ := realWeight x

private lemma one_le_realWeight (x : ℝ) : 1 ≤ realWeight x := by
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma realWeight_pos (x : ℝ) : 0 < realWeight x :=
  zero_lt_one.trans_le (one_le_realWeight x)

private lemma norm_weight (x : ℝ) : ‖weight x‖ = realWeight x := by
  simp [weight, Real.norm_of_nonneg (realWeight_pos x).le]

private lemma weight_ne_zero (x : ℝ) : weight x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_weight]; exact (realWeight_pos x).ne')

private lemma weight_growth : Function.HasTemperateGrowth weight := by
  have hs : Function.HasTemperateGrowth Real.sin := by
    refine ⟨Real.contDiff_sin, fun n => ⟨0, 1, fun x => ?_⟩⟩
    simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      using Real.abs_iteratedDeriv_sin_le_one n x
  unfold weight realWeight
  fun_prop

private def divideWeight (f : 𝓢(ℝ, ℂ)) : C₀(ℝ, ℂ) where
  toFun x := f x / weight x
  continuous_toFun := f.continuous.div weight_growth.1.continuous weight_ne_zero
  zero_at_infty' := by
    refine squeeze_zero_norm (a := fun x => ‖f x‖) (fun x => ?_) ?_
    · rw [norm_div, norm_weight]
      exact div_le_self (norm_nonneg _) (one_le_realWeight x)
    · exact tendsto_zero_iff_norm_tendsto_zero.mp (f.tendsto_cocompact)

private lemma divideWeight_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    divideWeight f x = f x / weight x := rfl

private def divideWeightCLM : 𝓢(ℝ, ℂ) →L[ℂ] C₀(ℝ, ℂ) :=
  SchwartzMap.mkCLMtoNormedSpace divideWeight
    (by intro f g; ext x; simp [divideWeight_apply, add_div])
    (by intro a f; ext x; simp [divideWeight_apply, smul_eq_mul, mul_div_assoc])
    (by
      refine ⟨{(0, 0)}, 1, zero_le_one, fun f => ?_⟩
      simp only [Finset.sup_singleton, schwartzSeminormFamily_apply, one_mul]
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      apply (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).2
      intro x
      change ‖f x / weight x‖ ≤ _
      rw [norm_div, norm_weight]
      exact (div_le_self (norm_nonneg _) (one_le_realWeight x)).trans
        (SchwartzMap.norm_le_seminorm ℂ f x))

private lemma divideWeightCLM_injective : Function.Injective divideWeightCLM := by
  intro f g h
  ext x
  exact (div_left_inj' (weight_ne_zero x)).mp
    (congrArg (fun u : C₀(ℝ, ℂ) => u x) h)

private def asLp (g : C₀(ℝ, ℂ)) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (g.toBCF.memLp_top (μ := volume)).toLp g

private lemma asLp_ae (g : C₀(ℝ, ℂ)) : asLp g =ᵐ[volume] g :=
  MemLp.coeFn_toLp _

private def asLpCLM : C₀(ℝ, ℂ) →L[ℂ] Lp ℂ ∞ (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := asLp
      map_add' := by intro f g; exact MemLp.toLp_add _ _
      map_smul' := by intro a f; exact MemLp.toLp_const_smul a _ }
    1 (by
      intro g
      change ‖asLp g‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (asLp_ae g)]
      apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
      exact eLpNormEssSup_le_of_ae_bound
        (Eventually.of_forall (fun x => g.toBCF.norm_coe_le_norm x)))

private def toDistribution : C₀(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  (TemperedDistribution.smulLeftCLM ℂ weight).comp
    ((Lp.toTemperedDistributionCLM ℂ volume ∞).comp asLpCLM)

private lemma toDistribution_apply (g : C₀(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    toDistribution g φ = ∫ x : ℝ, φ x * (weight x * g x) := by
  simp only [toDistribution, ContinuousLinearMap.comp_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistributionCLM_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [asLp_ae g] with x hx
  change SchwartzMap.smulLeftCLM ℂ weight φ x • asLp g x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply weight_growth, hx]
  simp [smul_eq_mul, mul_left_comm, mul_assoc]

private lemma eq_of_test_integrals {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x * f x) = ∫ x, φ x * g x) : f = g := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf hg
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable ?_
  intro u hu hcomp
  let v : 𝓢(ℝ, ℂ) :=
    (hcomp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu)
  have hv (x : ℝ) : v x = (u x : ℂ) := rfl
  simpa only [Complex.real_smul, hv] using h v

private lemma toDistribution_injective : Function.Injective toDistribution := by
  intro f g h
  have heq : (fun x => weight x * f x) = (fun x => weight x * g x) :=
    eq_of_test_integrals (weight_growth.1.continuous.mul (map_continuous f))
      (weight_growth.1.continuous.mul (map_continuous g)) (fun φ => by
        simpa only [toDistribution_apply] using congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) h)
  ext x
  exact mul_left_cancel₀ (weight_ne_zero x) (congrFun heq x)


private lemma sine_bound (x : ℝ) : ‖x‖ * ‖(Real.sin x : ℂ) / weight x‖ ≤ 1 := by
  rw [norm_div, norm_weight, Complex.norm_real, ← mul_div_assoc,
    Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul, div_le_iff₀ (realWeight_pos x), one_mul]
  unfold realWeight
  exact abs_le.2 ⟨by nlinarith [sq_nonneg (x * Real.sin x + 1)],
    by nlinarith [sq_nonneg (x * Real.sin x - 1)]⟩

private def dividedSine : C₀(ℝ, ℂ) where
  toFun x := (Real.sin x : ℂ) / weight x
  continuous_toFun :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).div weight_growth.1.continuous
      weight_ne_zero
  zero_at_infty' := by
    refine zero_at_infty_of_norm_le _ (fun ε hε => ⟨1 / ε, fun x hx => ?_⟩)
    by_contra! h
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h (norm_nonneg x)).trans (sine_bound x)))
      ((div_lt_iff₀ hε).mp hx)

private lemma weight_mul_dividedSine (x : ℝ) :
    weight x * dividedSine x = (Real.sin x : ℂ) :=
  mul_div_cancel₀ _ (weight_ne_zero x)

private lemma dividedSine_ne_zero : dividedSine ≠ 0 := by
  intro h
  have he := weight_mul_dividedSine (Real.pi / 2)
  rw [h] at he
  simp [Real.sin_pi_div_two] at he

/-- Smooth compactly supported cutoffs of sine converge after division by the weight. -/
private lemma dividedSine_mem_closure :
    dividedSine ∈ closure (range divideWeightCLM) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := ZeroAtInftyContinuousMapClass.norm_le dividedSine (ε / 2) (by positivity)
  let r : ℝ := max 1 R
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨r, r + 1, zero_lt_one.trans_le (le_max_left _ _), by linarith⟩
  let f : ℝ → ℂ := fun x => (χ x : ℂ) * (Real.sin x : ℂ)
  have hc : HasCompactSupport (fun x => (χ x : ℂ)) :=
    χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin)
  let φ : 𝓢(ℝ, ℂ) := hc.mul_right.toSchwartzMap hf
  refine ⟨divideWeightCLM φ, mem_range_self φ, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (show 0 ≤ ε / 2 by positivity)).2
  intro x
  change ‖((χ x : ℂ) * (Real.sin x : ℂ)) / weight x -
    (Real.sin x : ℂ) / weight x‖ ≤ ε / 2
  by_cases hx : ‖x‖ ≤ r
  · have hχ : χ x = 1 := χ.one_of_mem_closedBall (by
      simpa [χ, Metric.mem_closedBall, dist_zero_right] using hx)
    simpa [hχ] using (half_pos hε).le
  · rw [← sub_div, ← sub_one_mul, mul_div_assoc, norm_mul]
    have hχ : ‖(χ x : ℂ) - 1‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [χ.nonneg (x := x)], by linarith [χ.le_one (x := x)]⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
      (hR x ((le_max_right 1 R).trans_lt (lt_of_not_ge hx))).le

private lemma sine_periodic : OMA.S_mo_492638.IsPeriodicDistribution
    (toDistribution dividedSine) := by
  refine ⟨2 * Real.pi, by positivity, fun φ ψ h => ?_⟩
  simp only [toDistribution_apply, weight_mul_dividedSine]
  calc
    (∫ x : ℝ, ψ x * (Real.sin x : ℂ)) =
        ∫ x : ℝ, φ (x - 2 * Real.pi) * (Real.sin (x - 2 * Real.pi) : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by dsimp; rw [h x, Real.sin_sub_two_pi])
    _ = _ := integral_sub_right_eq_self (fun x : ℝ => φ x * (Real.sin x : ℂ)) _

private lemma no_exponential (ω : ℝ) (g : C₀(ℝ, ℂ)) :
    ¬ OMA.S_mo_492638.IsExpDistribution ω (toDistribution g) := by
  intro h
  have heq : (fun x => weight x * g x) =
      fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) :=
    eq_of_test_integrals (weight_growth.1.continuous.mul (map_continuous g)) (by fun_prop)
      (fun φ => by simpa only [toDistribution_apply] using h φ)
  have hone (n : ℕ) : ‖g ((n : ℝ) * Real.pi)‖ = 1 := by
    have hn := congrFun heq ((n : ℝ) * Real.pi)
    have hw : weight ((n : ℝ) * Real.pi) = 1 := by
      simp [weight, realWeight, Real.sin_nat_mul_pi]
    rw [hw, one_mul, mul_assoc, ← Complex.ofReal_mul] at hn
    rw [hn, Complex.norm_exp_I_mul_ofReal]
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos).mono_right atTop_le_cocompact
  have hlim := (tendsto_zero_iff_norm_tendsto_zero.mp (zero_at_infty g)).comp hseq
  have hzero : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := hlim.congr hone
  exact one_ne_zero (tendsto_const_nhds_iff.mp hzero)

end

end OMA.Mo492638Proof

open OMA.Mo492638Proof
open scoped SchwartzMap ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_492638.main := by
  let S := divideWeightCLM.toLinearMap.range
  let : NormedAddCommGroup S := inferInstance
  let : UniformSpace S := PseudoMetricSpace.toUniformSpace
  let : NormedSpace ℂ S := inferInstance
  let e : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] S :=
    LinearEquiv.ofInjective divideWeightCLM.toLinearMap divideWeightCLM_injective
  let j : S →L[ℂ] C₀(ℝ, ℂ) := S.subtypeL
  let J : UniformSpace.Completion S →L[ℂ] C₀(ℝ, ℂ) := j.fromCompletion
  have hJ : Isometry J :=
    (S.subtypeₗᵢ.isometry : Isometry j).completion_extension
  have hcoe (f : 𝓢(ℝ, ℂ)) : J ((e f : S) : UniformSpace.Completion S) = divideWeightCLM f :=
    j.fromCompletion_apply_coe (e f)
  refine ⟨S, inferInstance, inferInstance, e, toDistribution.comp J, ?_,
    toDistribution_injective.comp hJ.injective, ?_, ?_, ?_⟩
  · exact divideWeightCLM.continuous.subtype_mk _
  · intro f
    ext φ
    simp only [ContinuousLinearMap.comp_apply, hcoe, toDistribution_apply,
      SchwartzMap.toTemperedDistributionCLM_apply_apply, smul_eq_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      change φ x * (weight x * (f x / weight x)) = φ x * f x
      rw [mul_div_cancel₀ _ (weight_ne_zero x)]))
  · have hrange : Set.range divideWeightCLM ⊆ Set.range J := by
      rintro _ ⟨f, rfl⟩
      exact ⟨(e f : S), hcoe f⟩
    obtain ⟨b, hb⟩ := (closure_minimal hrange hJ.isClosedEmbedding.isClosed_range)
      dividedSine_mem_closure
    refine ⟨b, ?_, ?_⟩
    · change toDistribution (J b) ≠ 0
      rw [hb, ← map_zero toDistribution]
      exact fun he => dividedSine_ne_zero (toDistribution_injective he)
    · change OMA.S_mo_492638.IsPeriodicDistribution (toDistribution (J b))
      rw [hb]
      exact sine_periodic
  · exact fun ω b => no_exponential ω (J b)
