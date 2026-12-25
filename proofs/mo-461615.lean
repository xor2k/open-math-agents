import OMAStatements.S_mo_461615

open MeasureTheory Complex OMA.S_mo_461615

private lemma integ (c : ℂ) (f : ℝ → ℝ) (hf : Test f) :
    Integrable (fun s : ℝ => (f s : ℂ) * Complex.exp (c * s)) := by
  have hc : Continuous f := hf.1.continuous
  have h1 : Continuous fun s : ℝ => (f s : ℂ) * Complex.exp (c * s) := by fun_prop
  refine h1.integrable_of_hasCompactSupport ?_
  exact (hf.2.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_right

private lemma conj_hat (ω : ℝ) (f : ℝ → ℝ) :
    starRingEnd ℂ (hat ω f) = ∫ s : ℝ, (f s : ℂ) * Complex.exp (-(I * ω) * s) := by
  unfold hat
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  ring_nf

private lemma fact (ω a b : ℝ) (f g : ℝ → ℝ) (hf : Test f) (hg : Test g) :
    W ω a b f g = a * (starRingEnd ℂ (hat ω f) * hat ω g)
      + b * (hat ω f * starRingEnd ℂ (hat ω g)) := by
  set F : ℝ → ℂ := fun s => (f s : ℂ) * Complex.exp (-(I * ω) * s) with hF
  set F' : ℝ → ℂ := fun s => (f s : ℂ) * Complex.exp ((I * ω) * s) with hF'
  set G : ℝ → ℂ := fun s => (g s : ℂ) * Complex.exp (-(I * ω) * s) with hG
  set G' : ℝ → ℂ := fun s => (g s : ℂ) * Complex.exp ((I * ω) * s) with hG'
  have iF : Integrable F := integ _ f hf
  have iF' : Integrable F' := integ _ f hf
  have iG : Integrable G := integ _ g hg
  have iG' : Integrable G' := integ _ g hg
  have key : ∀ s t : ℝ, (f s : ℂ) * (g t : ℂ) *
      (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t)))
      = (a * F s) * G' t + (b * F' s) * G t := by
    intro s t
    have e1 : Complex.exp (-(I * ω * (s - t)))
        = Complex.exp (-(I * ω) * s) * Complex.exp ((I * ω) * t) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (I * ω * (s - t))
        = Complex.exp ((I * ω) * s) * Complex.exp (-(I * ω) * t) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e1, e2]
    simp only [hF, hF', hG, hG']
    ring
  have inner : ∀ s : ℝ, ∫ t : ℝ, (f s : ℂ) * (g t : ℂ) *
      (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t)))
      = (a * F s) * (∫ t, G' t) + (b * F' s) * (∫ t, G t) := by
    intro s
    simp only [key]
    rw [integral_add (iG'.const_mul _) (iG.const_mul _), integral_const_mul, integral_const_mul]
  unfold W
  simp only [inner]
  rw [integral_add ((iF.const_mul _).mul_const _) ((iF'.const_mul _).mul_const _),
    integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul,
    conj_hat, conj_hat]
  have h1 : hat ω f = ∫ t, F' t := rfl
  have h2 : hat ω g = ∫ t, G' t := rfl
  rw [h1, h2]
  ring

private lemma comm_part (ω b : ℝ) (hω : 0 < ω) (f g : ℝ → ℝ) (hf : Test f) (hg : Test g) :
    W ω (1 / (2 * ω) + b) b f g - W ω (1 / (2 * ω) + b) b g f
      = I * ∫ s : ℝ, ∫ t : ℝ, ((f s * g t * (Real.sin (ω * (t - s)) / ω) : ℝ) : ℂ) := by
  have hW : W ω (1 / (2 * ω)) 0 f g - W ω 0 (1 / (2 * ω)) f g
      = I * ∫ s : ℝ, ∫ t : ℝ, ((f s * g t * (Real.sin (ω * (t - s)) / ω) : ℝ) : ℂ) := by
    have cf : Continuous f := hf.1.continuous
    have cg : Continuous g := hg.1.continuous
    have isupp : ∀ a b : ℝ, Integrable (Function.uncurry fun s t : ℝ => (f s : ℂ) * (g t : ℂ) *
        (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t))))
        (volume.prod volume) := by
      intro a b
      refine Continuous.integrable_of_hasCompactSupport ?_ ?_
      · unfold Function.uncurry
        fun_prop
      · refine HasCompactSupport.intro (hf.2.prod hg.2) fun p hp => ?_
        rw [Set.mem_prod, not_and_or] at hp
        rcases hp with h | h
        · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport h]
        · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport h]
    have j1 := (isupp (1 / (2 * ω)) 0).integral_prod_left
    have j2 := (isupp 0 (1 / (2 * ω))).integral_prod_left
    simp only [Function.uncurry_apply_pair] at j1 j2
    unfold W
    rw [← integral_sub j1 j2, ← integral_const_mul]
    have i1 := (isupp (1 / (2 * ω)) 0).prod_right_ae
    have i2 := (isupp 0 (1 / (2 * ω))).prod_right_ae
    refine integral_congr_ae ?_
    filter_upwards [i1, i2] with s h1 h2
    simp only [Function.uncurry_apply_pair] at h1 h2
    rw [← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have e1 : Complex.exp (I * ω * (s - t))
        = Complex.cos ((ω : ℂ) * (s - t)) + Complex.sin ((ω : ℂ) * (s - t)) * I := by
      rw [← Complex.exp_mul_I]; ring_nf
    have e2 : Complex.exp (-(I * ω * (s - t)))
        = Complex.cos ((ω : ℂ) * (s - t)) - Complex.sin ((ω : ℂ) * (s - t)) * I := by
      have : -(I * ω * (s - t)) = (-((ω : ℂ) * (s - t))) * I := by ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have e3 : Complex.sin ((ω : ℂ) * (t - s)) = -Complex.sin ((ω : ℂ) * (s - t)) := by
      rw [← Complex.sin_neg]; ring_nf
    have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    simp only [e1, e2]
    push_cast
    rw [e3]
    field_simp
    ring
  rw [← hW, fact ω _ _ f g hf hg, fact ω _ _ g f hg hf, fact ω _ _ f g hf hg,
    fact ω _ _ f g hf hg]
  push_cast
  ring

private lemma positive (ω a b : ℝ) (f : ℝ → ℝ) (hf : Test f) :
    W ω a b f f = (((a + b) * Complex.normSq (hat ω f) : ℝ) : ℂ) := by
  rw [fact ω a b f f hf hf, mul_comm (starRingEnd ℂ (hat ω f)), Complex.mul_conj]
  push_cast
  ring

private lemma eom_hat (ω : ℝ) (h : ℝ → ℝ) (hh : Test h) :
    hat ω (fun t => deriv (deriv h) t + ω ^ 2 * h t) = 0 := by
  have h2 : ContDiff ℝ 2 h := hh.1.of_le (WithTop.coe_le_coe.2 le_top)
  have d1 : Differentiable ℝ h := h2.differentiable (by norm_num)
  have h1' : ContDiff ℝ 1 (deriv h) := by
    have := (contDiff_succ_iff_deriv (n := 1) (f := h)).1 h2
    exact this.2.2
  have d2 : Differentiable ℝ (deriv h) := h1'.differentiable (by norm_num)
  have c2 : Continuous (deriv (deriv h)) := h1'.continuous_deriv le_rfl
  have c1 : Continuous (deriv h) := h1'.continuous
  have c0 : Continuous h := d1.continuous
  have s1 : HasCompactSupport (deriv h) := hh.2.deriv
  have s2 : HasCompactSupport (deriv (deriv h)) := s1.deriv
  set e : ℝ → ℂ := fun s => Complex.exp (I * ω * s) with he
  have de : ∀ s : ℝ, HasDerivAt e (I * ω * e s) s := by
    intro s
    have : HasDerivAt (fun s : ℝ => I * ω * (s : ℂ)) (I * ω) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul (I * ω)
    exact this.cexp.congr_deriv (by simp only [he]; ring)
  set P : ℝ → ℂ := fun s => ((deriv h s : ℝ) : ℂ) * e s - (h s : ℂ) * (I * ω * e s) with hP
  set Q : ℝ → ℂ := fun s => ((deriv (deriv h) s + ω ^ 2 * h s : ℝ) : ℂ) * e s with hQ
  have dP : ∀ s, HasDerivAt P (Q s) s := by
    intro s
    have a1 := ((d2 s).hasDerivAt.ofReal_comp).mul (de s)
    have a2 := ((d1 s).hasDerivAt.ofReal_comp).mul ((de s).const_mul (I * ω))
    refine (a1.sub a2).congr_deriv ?_
    simp only [hQ]
    push_cast
    linear_combination (-(h s : ℂ) * (ω : ℂ) ^ 2 * e s) * Complex.I_sq
  have ce : Continuous e := by simp only [he]; fun_prop
  have sofr : ∀ u : ℝ → ℝ, HasCompactSupport u → HasCompactSupport (fun s => (u s : ℂ)) :=
    fun u hu => hu.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have iP : Integrable P := by
    refine Integrable.sub ?_ ?_
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ((sofr _ s1).mul_right)
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ((sofr _ hh.2).mul_right)
  have iQ : Integrable Q := by
    have : Q = fun s => ((deriv (deriv h) s : ℝ) : ℂ) * e s + (ω : ℂ) ^ 2 * ((h s : ℂ) * e s) := by
      funext s
      simp only [hQ]
      push_cast
      ring
    rw [this]
    refine Integrable.add ?_ (Integrable.const_mul ?_ _)
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ((sofr _ s2).mul_right)
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ((sofr _ hh.2).mul_right)
  exact integral_eq_zero_of_hasDerivAt_of_integrable dP iQ iP

private lemma eom (ω a b : ℝ) (f h : ℝ → ℝ) (hf : Test f) (hh : Test h) :
    W ω a b f (fun t => deriv (deriv h) t + ω ^ 2 * h t) = 0 := by
  have hg : Test (fun t => deriv (deriv h) t + ω ^ 2 * h t) := by
    have h1 := (contDiff_infty_iff_deriv.1 hh.1).2
    have h2 := (contDiff_infty_iff_deriv.1 h1).2
    exact ⟨h2.add (contDiff_const.mul hh.1), hh.2.deriv.deriv.add (hh.2.mul_left)⟩
  rw [fact ω a b f _ hf hg, eom_hat ω h hh]
  simp

private lemma exists_test (ω : ℝ) (hω : 0 < ω) : ∃ f, Test f ∧ hat ω f ≠ 0 := by
  have hr : 0 < 1 / ω := by positivity
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / ω / 2, 1 / ω, by positivity, by linarith⟩
  have hf : Test φ := ⟨φ.contDiff, φ.hasCompactSupport⟩
  refine ⟨φ, hf, fun h0 => ?_⟩
  have i := integ (I * ω) φ hf
  have hre : (hat ω φ).re = ∫ s : ℝ, φ s * Real.cos (ω * s) := by
    unfold hat
    rw [← RCLike.re_to_complex, ← integral_re i]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    have : I * (ω : ℂ) * (s : ℂ) = ((ω * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hcos : ∀ s : ℝ, φ s ≠ 0 → 0 < Real.cos (ω * s) := by
    intro s hs
    have hmem : s ∈ Metric.ball (0 : ℝ) (1 / ω) := by
      have : s ∈ Function.support φ := hs
      rwa [φ.support_eq] at this
    rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_div_iff₀ hω] at hmem
    have h1 : |ω * s| < 1 := by
      rw [abs_mul, abs_of_pos hω, mul_comm]; exact hmem
    rw [abs_lt] at h1
    have := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hpos : 0 < ∫ s : ℝ, φ s * Real.cos (ω * s) := by
    have cφ : Continuous φ := φ.continuous
    have c : Continuous fun s => φ s * Real.cos (ω * s) := by fun_prop
    refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (φ.hasCompactSupport.mul_right) (fun s => ?_) ?_
    · by_cases hs : φ s = 0
      · simp [hs]
      · exact mul_nonneg φ.nonneg (hcos s hs).le
    · have : φ (0 : ℝ) = 1 := φ.one_of_mem_closedBall
        (Metric.mem_closedBall_self φ.rIn_pos.le)
      simp [this]
  rw [h0, Complex.zero_re] at hre
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_461615.main := by
  intro ω hω
  refine ⟨fact ω, fun b => comm_part ω b hω, fun a b _ _ f hf => positive ω a b f hf,
    eom ω, ?_⟩
  obtain ⟨f, hf, hne⟩ := exists_test ω hω
  refine ⟨f, hf, fun b b' h => ?_⟩
  rw [positive ω _ _ f hf, positive ω _ _ f hf, Complex.ofReal_inj] at h
  have := mul_right_cancel₀ (Complex.normSq_pos.2 hne).ne' h
  linarith
