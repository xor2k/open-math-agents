import OMAStatements.S_mo_372650

open OMA.S_mo_372650 MeasureTheory Filter
open scoped Topology ContDiff

namespace OMA.P372650

noncomputable def b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

noncomputable def cut (R : ℝ) (z : ℂ) : ℂ := ((b (R⁻¹ • z) : ℝ) : ℂ)

theorem cut_smooth (R : ℝ) : ContDiff ℝ 1 (cut R) :=
  Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_const_smul R⁻¹))

theorem cut_one (R : ℝ) (hR : 0 < R) (z : ℂ) (hz : ‖z‖ ≤ R) : cut R z = 1 := by
  have : b (R⁻¹ • z) = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_iff₀ hR]
    change ‖z‖ ≤ R * 1
    linarith
  unfold cut
  rw [this, Complex.ofReal_one]

theorem cut_compact (R : ℝ) (hR : 0 < R) : HasCompactSupport (cut R) := by
  have : HasCompactSupport (fun z : ℂ => b (R⁻¹ • z)) :=
    b.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  exact this.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero

/-- dbar of the unscaled cutoff. -/
noncomputable def g (z : ℂ) : ℂ := dbar (cut 1) z

theorem g_cont : Continuous g := by
  have h := (cut_smooth 1).continuous_fderiv one_ne_zero
  exact ((h.clm_apply continuous_const).add
    (continuous_const.mul (h.clm_apply continuous_const))).div_const _

theorem g_compact : HasCompactSupport g := by
  have h := (cut_compact 1 one_pos).fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : ℂ →L[ℝ] ℂ => (L 1 + Complex.I * L Complex.I) / 2) (by simp)

theorem g_zero (z : ℂ) (hz : ‖z‖ < 1) : g z = 0 := by
  have : cut 1 =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact cut_one 1 one_pos w (mem_ball_zero_iff.1 hw).le
  simp [g, dbar, this.fderiv_eq]

theorem dbar_cut (R : ℝ) (z : ℂ) : dbar (cut R) z = (R⁻¹ : ℝ) • g (R⁻¹ • z) := by
  have e : cut R = fun w => cut 1 (R⁻¹ • w) := by
    funext w; simp [cut]
  have d : HasFDerivAt (cut R)
      ((fderiv ℝ (cut 1) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
    rw [e]
    exact ((cut_smooth 1).differentiable one_ne_zero (R⁻¹ • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul R⁻¹)
  simp only [g, dbar, d.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  simp only [Complex.real_smul]
  ring

theorem parts (u χ : ℂ → ℂ) (hu : ContDiff ℝ 1 u) (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) : ∫ z, dbar u z * χ z = -∫ z, u z * dbar χ z := by
  have cu := hu.continuous
  have cχ := hχ.continuous
  have du := hu.continuous_fderiv one_ne_zero
  have dχ := hχ.continuous_fderiv one_ne_zero
  have i1 : ∀ v : ℂ, Integrable fun z => fderiv ℝ u z v * χ z := fun v =>
    ((du.clm_apply continuous_const).mul cχ).integrable_of_hasCompactSupport hc.mul_left
  have i2 : ∀ v : ℂ, Integrable fun z => u z * fderiv ℝ χ z v := fun v =>
    (cu.mul (dχ.clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v).mul_left
  have key : ∀ v : ℂ, ∫ z, fderiv ℝ u z v * χ z = -∫ z, u z * fderiv ℝ χ z v := by
    intro v
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := u) (g := χ)
      (v := v) (i1 v) (i2 v)
      ((cu.mul cχ).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ => hu.differentiable one_ne_zero x) (fun x _ => hχ.differentiable one_ne_zero x)
    rw [this, neg_neg]
  have e1 : (fun z => dbar u z * χ z)
      = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ u z 1 * χ z)
        + (Complex.I / 2) * (fderiv ℝ u z Complex.I * χ z) := by
    funext z; unfold dbar; ring
  have e2 : (fun z => u z * dbar χ z)
      = fun z => (2 : ℂ)⁻¹ * (u z * fderiv ℝ χ z 1)
        + (Complex.I / 2) * (u z * fderiv ℝ χ z Complex.I) := by
    funext z; unfold dbar; ring
  rw [e1, e2, integral_add ((i1 _).const_mul _) ((i1 _).const_mul _),
    integral_add ((i2 _).const_mul _) ((i2 _).const_mul _)]
  simp only [integral_const_mul, key]
  ring

theorem no_L2 (u : ℂ → ℂ) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport (dbar u))
    (hne : ∫ z, dbar u z ≠ 0) : ¬ MemLp u 2 volume := by
  intro hL
  apply hne
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set M := ∫ z, ‖g z‖ ^ (2 : ℝ) with hM
  set tail : ℝ → ℝ := fun R => ∫ z, ‖(Metric.ball (0 : ℂ) R)ᶜ.indicator u z‖ ^ (2 : ℝ) with htail
  have two : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have gL : MemLp g 2 volume := g_cont.memLp_of_hasCompactSupport g_compact
  have int2 : Integrable fun z => ‖u z‖ ^ (2 : ℝ) := by
    have := hL.integrable_norm_rpow two_ne_zero (by norm_num)
    simpa using this
  have tail0 : Tendsto tail atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
      (F := fun R z => ‖(Metric.ball (0 : ℂ) R)ᶜ.indicator u z‖ ^ (2 : ℝ)) (f := fun _ => (0:ℝ))
      (fun z => ‖u z‖ ^ (2 : ℝ))
      (Eventually.of_forall fun R =>
        (((hu.continuous.aestronglyMeasurable.indicator
          Metric.isOpen_ball.measurableSet.compl).norm.aemeasurable).pow_const
          (2:ℝ)).aestronglyMeasurable)
      (Eventually.of_forall fun R => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self _ _) two_pos.le)
      int2
      (Eventually.of_forall fun z => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop ‖z‖] with R hR
        rw [Set.indicator_of_notMem (by simpa using hR)]
        simp)
    simpa [htail] using h
  have bound : ∀ R : ℝ, 0 < R → r < R →
      ‖∫ z, dbar u z‖ ≤ tail R ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    intro R hR hrR
    have e0 : ∫ z, dbar u z = ∫ z, dbar u z * cut R z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases h : dbar u z = 0
      · simp [h]
      · have : ‖z‖ ≤ r := by
          have := hr (subset_tsupport _ h)
          simpa using this
        simp only [cut_one R hR z (this.trans hrR.le), mul_one]
    rw [e0, parts u (cut R) hu (cut_smooth R) (cut_compact R hR), norm_neg]
    have vanish : ∀ z, ‖u z * dbar (cut R) z‖
        ≤ ‖(Metric.ball (0 : ℂ) R)ᶜ.indicator u z‖ * ‖dbar (cut R) z‖ := by
      intro z
      by_cases h : z ∈ Metric.ball (0 : ℂ) R
      · have : g (R⁻¹ • z) = 0 := by
          apply g_zero
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR, mul_one]
          exact mem_ball_zero_iff.1 h
        rw [dbar_cut, this, smul_zero, mul_zero, norm_zero]
        positivity
      · rw [Set.indicator_of_mem (Set.mem_compl h), norm_mul]
    have dL : MemLp (dbar (cut R)) 2 volume := by
      have e : dbar (cut R) = fun z => (R⁻¹ : ℝ) • g (R⁻¹ • z) := funext (dbar_cut R)
      rw [e]
      have q : MemLp (fun z : ℂ => g (R⁻¹ • z)) 2 volume :=
        (g_cont.comp (continuous_const_smul _)).memLp_of_hasCompactSupport
          (g_compact.comp_smul (inv_ne_zero hR.ne'))
      exact MemLp.const_smul q (R⁻¹ : ℝ)
    have iL : MemLp ((Metric.ball (0 : ℂ) R)ᶜ.indicator u) 2 volume :=
      hL.indicator Metric.isOpen_ball.measurableSet.compl
    have scale : ∫ z, ‖dbar (cut R) z‖ ^ (2 : ℝ) = M := by
      have e : (fun z => ‖dbar (cut R) z‖ ^ (2 : ℝ))
          = fun z => (R⁻¹) ^ 2 * (fun w => ‖g w‖ ^ (2 : ℝ)) (R⁻¹ • z) := by
        funext z
        simp only [dbar_cut, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, Real.rpow_two]
        ring
      rw [e, integral_const_mul,
        Measure.integral_comp_inv_smul_of_nonneg volume (fun w => ‖g w‖ ^ (2 : ℝ)) hR.le,
        Complex.finrank_real_complex, smul_eq_mul, ← hM]
      field_simp
    have H := integral_mul_norm_le_Lp_mul_Lq (μ := volume)
      (f := (Metric.ball (0 : ℂ) R)ᶜ.indicator u) (g := dbar (cut R)) (p := 2) (q := 2)
      (by rw [Real.holderConjugate_iff]; norm_num) (by rwa [two]) (by rwa [two])
    rw [scale] at H
    refine le_trans (norm_integral_le_integral_norm _) (le_trans ?_ H)
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) ?_
      (Eventually.of_forall vanish)
    exact iL.norm.integrable_mul dL.norm
  have lim : Tendsto (fun R => tail R ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (tail0.rpow_const (p := 1 / 2) (Or.inr (by norm_num))).mul_const (M ^ (1 / 2 : ℝ))
    rwa [Real.zero_rpow (by norm_num), zero_mul] at h
  have : ‖∫ z, dbar u z‖ ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop r] with R h1 h2
    exact bound R h1 h2
  exact norm_le_zero_iff.1 this

/-- A primitive which decays like 1 over z. -/
noncomputable def step (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

noncomputable def h (s : ℝ) : ℝ := step s / s

theorem step_smooth : ContDiff ℝ (⊤ : ℕ∞) step :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem h_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 1
  · have : h =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      have : Real.smoothTransition (t - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.1 ht])
      simp [h, step, this]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact step_smooth.contDiffAt.div contDiffAt_id (by linarith)

noncomputable def u0 (z : ℂ) : ℂ := (starRingEnd ℂ) z * ((h (Complex.normSq z) : ℝ) : ℂ)

noncomputable def f0 (z : ℂ) : ℂ := ((deriv step (Complex.normSq z) : ℝ) : ℂ)

theorem normSq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => Complex.normSq z) := by
  have e : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := by
    funext z; exact Complex.normSq_apply z
  rw [e]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem u0_smooth : ContDiff ℝ (⊤ : ℕ∞) u0 :=
  Complex.conjCLE.contDiff.mul (Complex.ofRealCLM.contDiff.comp (h_smooth.comp normSq_smooth))

theorem dbar_u0 (z : ℂ) : dbar u0 z = f0 z := by
  set s := Complex.normSq z with hs
  have hd : DifferentiableAt ℝ h s := (h_smooth.differentiable (by simp)) s
  have n : HasFDerivAt (fun z : ℂ => Complex.normSq z)
      (z.re • Complex.reCLM + z.re • Complex.reCLM
        + (z.im • Complex.imCLM + z.im • Complex.imCLM)) z := by
    have e : (fun z : ℂ => Complex.normSq z) = fun z => z.re * z.re + z.im * z.im := by
      funext z; exact Complex.normSq_apply z
    rw [e]
    exact (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have c : HasFDerivAt (fun z : ℂ => ((h (Complex.normSq z) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (deriv h s • (z.re • Complex.reCLM + z.re • Complex.reCLM
        + (z.im • Complex.imCLM + z.im • Complex.imCLM)))) z :=
    by
      have q : HasFDerivAt (fun z : ℂ => h (Complex.normSq z))
          (deriv h s • (z.re • Complex.reCLM + z.re • Complex.reCLM
            + (z.im • Complex.imCLM + z.im • Complex.imCLM))) z :=
        HasDerivAt.comp_hasFDerivAt (h₂ := h) z hd.hasDerivAt n
      exact Complex.ofRealCLM.hasFDerivAt.comp z q
  have k : HasFDerivAt (fun z : ℂ => (starRingEnd ℂ) z)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := Complex.conjCLE.hasFDerivAt
  have t := k.mul c
  have key : s * deriv h s + h s = deriv step s := by
    have e : step = fun t => t * h t := by
      funext t
      by_cases ht : t = 0
      · subst ht
        have : Real.smoothTransition (0 - 1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by norm_num)
        simp only [step, this, zero_mul]
      · rw [h, mul_div_cancel₀ _ ht]
    have : HasDerivAt step (1 * h s + s * deriv h s) s := by
      rw [e]; exact (hasDerivAt_id s).mul hd.hasDerivAt
    rw [this.deriv]; ring
  have t' : HasFDerivAt u0 _ z := t
  unfold dbar f0
  rw [t'.fderiv, ← hs, ← key]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply, map_one, Complex.conj_I,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  rw [hs, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

theorem step_deriv_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv step) := by
  have := (contDiff_infty_iff_deriv.1 step_smooth).2
  exact this

theorem f0_smooth : ContDiff ℝ (⊤ : ℕ∞) f0 :=
  Complex.ofRealCLM.contDiff.comp (step_deriv_smooth.comp normSq_smooth)

theorem step_deriv_zero (s : ℝ) (hs : 2 < s) : deriv step s = 0 := by
  have : step =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.1 ht])
  rw [this.deriv_eq, deriv_const]

theorem f0_compact : HasCompactSupport f0 := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => ?_
  have : 2 < ‖z‖ := by simpa using hz
  have : 2 < Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith
  simp [f0, step_deriv_zero _ this]

theorem f0_int : ∫ z, f0 z ≠ 0 := by
  have mono : Monotone step := fun a c hac =>
    Real.smoothTransition.monotone (sub_le_sub_right hac 1)
  have nonneg : ∀ z : ℂ, 0 ≤ deriv step (Complex.normSq z) := fun z => mono.deriv_nonneg
  have e1 : step 1 = 0 := by
    simp [step, Real.smoothTransition.zero_of_nonpos]
  have e2 : step 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope step one_lt_two step_smooth.continuous.continuousOn
    (step_smooth.differentiable (by simp)).differentiableOn
  rw [e1, e2] at hcd
  have c0 : (0:ℝ) ≤ c := by linarith [hc.1]
  have pos : 0 < ∫ z : ℂ, deriv step (Complex.normSq z) := by
    have cont : Continuous fun z : ℂ => deriv step (Complex.normSq z) :=
      step_deriv_smooth.continuous.comp normSq_smooth.continuous
    have cs : HasCompactSupport fun z : ℂ => deriv step (Complex.normSq z) :=
      f0_compact.comp_left (g := Complex.re) Complex.zero_re
    refine cont.integral_pos_of_hasCompactSupport_nonneg_nonzero cs nonneg
      (x := ((Real.sqrt c : ℝ) : ℂ)) ?_
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt c0, hcd]
    norm_num
  unfold f0
  rw [integral_complex_ofReal]
  exact_mod_cast pos.ne'

end OMA.P372650

theorem OMA.solution : type_of% @OMA.S_mo_372650.main := by
  refine ⟨OMA.P372650.no_L2, OMA.P372650.f0, OMA.P372650.u0, OMA.P372650.f0_smooth,
    OMA.P372650.f0_compact, OMA.P372650.f0_int, OMA.P372650.u0_smooth, OMA.P372650.dbar_u0,
    fun u hu h => ?_⟩
  have e : dbar u = OMA.P372650.f0 := funext h
  refine OMA.P372650.no_L2 u hu ?_ ?_
  · rw [e]; exact OMA.P372650.f0_compact
  · rw [e]; exact OMA.P372650.f0_int
