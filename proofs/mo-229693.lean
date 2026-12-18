import OMAStatements.S_mo_229693

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_229693
open scoped NNReal Topology ENNReal

private lemma trunc_limit (f : ℝ → ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun a : ℝ => (hf.indicator measurableSet_Ioi).toLp (truncate f a))
      atBot (𝓝 (hf.toLp f)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (truncate f)
    (fun _ => hf.indicator measurableSet_Ioi) f hf).2
  have h : Tendsto (fun a : ℝ => ∫⁻ x, ‖(truncate f a - f) x‖ₑ ^ (2 : ℝ))
      atBot (𝓝 (∫⁻ _ : ℝ, (0 : ℝ≥0∞))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x => ‖f x‖ₑ ^ (2 : ℝ)) (Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ae_of_all _ fun x => ?_) ?_
      (ae_of_all _ fun x => ?_)
    · exact ((show MemLp (truncate f a - f) 2 volume from
        (hf.indicator measurableSet_Ioi).sub hf).aestronglyMeasurable.enorm).pow_const _
    · by_cases hx : x ∈ Ioi a <;> simp [truncate, hx]
    · simpa using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num) (by norm_num) hf.2).ne
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot x] with a ha
      simp [truncate, ha]
  simp only [lintegral_zero] at h
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_ofNat]
  simpa [Function.comp_def] using! (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp h

private noncomputable def kernel (x : ℝ) := Real.sqrt x * Real.exp (-x)

private lemma good : MemLp kernel 2 (volume.restrict (Ioi 0)) := by
  apply (memLp_two_iff_integrable_sq
    (show Continuous kernel by unfold kernel; fun_prop).aestronglyMeasurable).2
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := 1) (p := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  apply Integrable.congr h
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  have hx0 : 0 < x := hx
  simp only [kernel, Real.rpow_one, mul_pow, Real.sq_sqrt hx0.le]
  rw [sq, ← Real.exp_add, show -2 * x = -x + -x by ring]

private lemma dk (x : ℝ) (hx : 0 < x) :
    HasDerivAt kernel ((1 / (2 * Real.sqrt x)) * Real.exp (-x) +
      Real.sqrt x * (Real.exp (-x) * -1)) x := by
  exact (Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_id' x).neg.exp

private lemma bad : ¬ MemLp (deriv kernel) 2 (volume.restrict (Ioi 0)) := by
  intro h
  have hi : IntegrableOn (fun x => (deriv kernel x + kernel x)^2) (Ioo 0 1) :=
    (h.add good).integrable_sq.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  suffices hh : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) by
    exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hh)
  simp only [Real.rpow_neg_one]
  refine (Integrable.const_mul hi (4 * Real.exp 1 ^ 2)).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have he : 1 ≤ Real.exp 1 * Real.exp (-x) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [hx.2]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), (dk x hx0).deriv]
  unfold kernel
  have hs := Real.sqrt_pos.2 hx0
  calc
    x⁻¹ ≤ (Real.exp 1 * Real.exp (-x)) ^ 2 / x := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hx0.le
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hx0.le]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_229693.main := by
  intro Ω m P _ ℱ W
  constructor
  · intro t f hf
    exact (W.continuous.tendsto _).comp (trunc_limit _ hf)
  · have hz (t : ℝ≥0) : rateIntegrand kernel 0 t = 0 := by
      ext s
      simp [rateIntegrand, Set.indicator]
    have hr (t : ℝ≥0) : MemLp (rateIntegrand kernel 0 t) 2 volume := by
      rw [hz]
      exact MemLp.zero
    refine ⟨kernel, 0, 0, 0, hr, good, fun x hx =>
      (dk x hx).differentiableAt.differentiableWithinAt, fun _ => le_rfl, bad,
      ?_, fun _ => continuous_const, martingale_zero ℝ ℱ P⟩
    intro t
    have ht : (hr t).toLp (rateIntegrand kernel 0 t) = 0 := by
      apply Lp.ext
      exact (hr t).coeFn_toLp.trans ((hz t).eventuallyEq.trans (Lp.coeFn_zero ℝ 2 volume).symm)
    rw [ht, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
    simp [hω]
