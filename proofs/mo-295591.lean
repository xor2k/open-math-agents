import OMAStatements.S_mo_295591

open OMA.S_mo_295591
open MeasureTheory Filter Set
open scoped ENNReal Topology

private lemma accumulation_deriv {X : ℝ → ℝ} (hX : Continuous X) (t : ℝ) :
    HasDerivAt (accumulation X) (X t ^ 2) t := by
  have h : Continuous (fun s => X s ^ 2) := hX.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

private lemma accumulation_nonneg (X : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ accumulation X t :=
  intervalIntegral.integral_nonneg_of_forall ht (fun s => sq_nonneg (X s))

private lemma accumulation_le {X : ℝ → ℝ} (hX : Continuous X) {t r : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r) (h : ∀ s ∈ Icc 0 t, |X s| ≤ r) :
    accumulation X t ≤ t * r ^ 2 := by
  have hsq : Continuous (fun s => X s ^ 2) := hX.pow 2
  calc
    accumulation X t ≤ ∫ _ in (0 : ℝ)..t, r ^ 2 :=
      intervalIntegral.integral_mono_on ht (hsq.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun s hs => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (X s)) hr).2 (h s hs)
    _ = t * r ^ 2 := by simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma stateY_deriv {X : ℝ → ℝ} (hX : Continuous X) (t : ℝ) :
    HasDerivAt (stateY X) (-(1 - X t ^ 2) * stateY X t) t := by
  have hd := ((hasDerivAt_id t).neg.add (accumulation_deriv hX t)).exp
  convert hd using 1
  · rfl
  · simp only [stateY, Pi.add_apply, Pi.neg_apply, id_eq]
    ring

private lemma stateY_le_one {X : ℝ → ℝ} (hX : Continuous X) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, |X s| ≤ 1) : stateY X t ≤ 1 := by
  rw [stateY, ← Real.exp_zero, Real.exp_le_exp]
  have hacc := accumulation_le hX ht (by norm_num : (0 : ℝ) ≤ 1) h
  linarith

private lemma lintegral_exp_neg :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t))) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
    (Eventually.of_forall fun t => (Real.exp_pos (-t)).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private lemma baseline_le (X : ℝ → ℝ) :
    (fun t => ENNReal.ofReal (Real.exp (-t))) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => ENNReal.ofReal (stateY X t)) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_add_of_nonneg_right
    (accumulation_nonneg X (mem_Ioi.mp ht).le)))

private lemma performance_ge_one (X : ℝ → ℝ) : (1 : ℝ≥0∞) ≤ performance X := by
  rw [← lintegral_exp_neg]
  exact lintegral_mono_ae (baseline_le X)

private lemma deriv_zero_on_pos {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : ∀ s, 0 < s → f s = 0) : HasDerivAt f 0 t := by
  apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
  exact (eventually_of_mem (Ioi_mem_nhds ht)) h

private lemma performance_eq_one {X : ℝ → ℝ} (hX : Continuous X) :
    performance X = 1 ↔ ∀ t, 0 ≤ t → X t = 0 := by
  constructor
  · intro hperf
    have hY : Continuous (stateY X) := continuous_iff_continuousAt.mpr fun t =>
      (stateY_deriv hX t).continuousAt
    have hfin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t))) ≠ ∞ := by
      rw [lintegral_exp_neg]
      exact ENNReal.one_ne_top
    have hle : performance X ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) := by
      rw [hperf, lintegral_exp_neg]
    have hAE := ae_eq_of_ae_le_of_lintegral_le (baseline_le X) hfin
      ((ENNReal.continuous_ofReal.comp hY).measurable.aemeasurable) hle
    have hEq : (fun t : ℝ => Real.exp (-t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] stateY X := by
      filter_upwards [hAE] with t ht
      exact (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 ht
    have hOn := Measure.eqOn_open_of_ae_eq hEq isOpen_Ioi
      (Real.continuous_exp.comp continuous_id.neg).continuousOn hY.continuousOn
    have hacc : ∀ t, 0 < t → accumulation X t = 0 := by
      intro t ht
      have he := Real.exp_injective (hOn ht)
      change -t = -t + accumulation X t at he
      linarith
    have hZero : EqOn X (fun _ => 0) (Ioi 0) := by
      intro t ht
      have hs := (accumulation_deriv hX t).unique (deriv_zero_on_pos ht hacc)
      exact sq_eq_zero_iff.mp hs
    have hClosed := hZero.closure hX continuous_const
    rw [closure_Ioi] at hClosed
    exact fun t ht => hClosed ht
  · intro hzero
    unfold performance
    rw [← lintegral_exp_neg]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
    have hacc : accumulation X t = 0 := calc
      accumulation X t = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht']
        exact fun s hs => by simp [hzero s hs.1]
      _ = 0 := intervalIntegral.integral_zero
    simp [stateY, hacc]

private lemma control_eq_half {X u : ℝ → ℝ} (h : trajectory X u)
    (he : performance X = 1) : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), u t = 1 / 2 := by
  have hzero := (performance_eq_one h.1).mp he
  filter_upwards [h.2.2.2, ae_restrict_mem (μ := volume)
    (measurableSet_Ioi (a := (0 : ℝ)))] with t hd ht
  have heq := hd.2.unique (deriv_zero_on_pos ht fun s hs => hzero s hs.le)
  linarith

private lemma bangBang_cost_gt_one {X u : ℝ → ℝ} (h : trajectory X u) (hb : bangBang u) :
    (1 : ℝ≥0∞) < performance X := by
  refine lt_of_le_of_ne (performance_ge_one X) fun he => ?_
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), False := by
    filter_upwards [control_eq_half h he.symm, hb] with t ht hu
    rcases hu with hu | hu <;> linarith
  have hnull : volume (Ioi (0 : ℝ)) = 0 := by
    rw [ae_iff] at hfalse
    simpa only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
  exact (Measure.measure_Ioi_pos volume (0 : ℝ)).ne' hnull

private lemma performance_bound {X : ℝ → ℝ} {r : ℝ} (hX : Continuous X) (hr : 0 ≤ r)
    (hr₁ : r < 1) (h : ∀ t, 0 ≤ t → |X t| ≤ r) :
    performance X ≤ ENNReal.ofReal (1 / (1 - r ^ 2)) := by
  have ha : r ^ 2 - 1 < 0 := by nlinarith
  calc
    performance X ≤ ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp ((r ^ 2 - 1) * t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have hacc := accumulation_le hX (mem_Ioi.mp ht).le hr (fun s hs => h s hs.1)
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith
    _ = ENNReal.ofReal (1 / (1 - r ^ 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi ha 0)
        (Eventually.of_forall fun t => (Real.exp_pos ((r ^ 2 - 1) * t)).le),
        integral_exp_mul_Ioi ha]
      rw [mul_zero, Real.exp_zero, neg_div, ← div_neg, neg_sub]

private lemma oscillatingState_continuous (r : ℝ) : Continuous (oscillatingState r) := by
  unfold oscillatingState
  fun_prop

private lemma oscillatingState_bounds {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ oscillatingState r t ∧ oscillatingState r t ≤ r := by
  have hc : 0 ≤ r / Real.pi := div_nonneg hr.le Real.pi_pos.le
  unfold oscillatingState
  exact ⟨mul_nonneg hc (Real.arccos_nonneg _),
    (mul_le_mul_of_nonneg_left (Real.arccos_le_pi _) hc).trans_eq
      (div_mul_cancel₀ _ Real.pi_ne_zero)⟩

private lemma oscillatingControl_values (r t : ℝ) :
    oscillatingControl r t = 0 ∨ oscillatingControl r t = 1 := by
  unfold oscillatingControl
  split_ifs <;> simp

private lemma oscillatingState_deriv {r t : ℝ} (hr : 0 < r)
    (hs : Real.sin (frequency r * t) ≠ 0) :
    HasDerivAt (oscillatingState r) (oscillatingControl r t - 1 / 2) t := by
  have hc₁ : Real.cos (frequency r * t) ≠ -1 := fun he =>
    hs (Real.sin_eq_zero_iff_cos_eq.mpr (Or.inr he))
  have hc₂ : Real.cos (frequency r * t) ≠ 1 := fun he =>
    hs (Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl he))
  have hroot : √(1 - Real.cos (frequency r * t) ^ 2) = |Real.sin (frequency r * t)| := by
    rw [← Real.sin_sq, Real.sqrt_sq_eq_abs]
  have hhalf : r / Real.pi * frequency r = 1 / 2 := by
    rw [frequency, div_mul_div_comm, mul_comm 2 r, mul_comm r Real.pi, ← mul_assoc,
      div_mul_cancel_left₀ (mul_ne_zero Real.pi_ne_zero hr.ne'), one_div]
  have hcoef : oscillatingControl r t - 1 / 2 =
      r / Real.pi * (-(1 / |Real.sin (frequency r * t)|) *
        (-Real.sin (frequency r * t) * frequency r)) := calc
    oscillatingControl r t - 1 / 2 =
        1 / 2 * (Real.sin (frequency r * t) / |Real.sin (frequency r * t)|) := by
      unfold oscillatingControl
      rcases lt_or_gt_of_ne hs with hn | hp
      · rw [if_neg hn.not_gt, abs_of_neg hn, div_neg, div_self hs]
        norm_num
      · rw [if_pos hp, abs_of_pos hp, div_self hs]
        norm_num
    _ = _ := by
      rw [← hhalf]
      ring
  have hd := ((Real.hasDerivAt_arccos hc₁ hc₂).comp t
    (((hasDerivAt_id t).const_mul (frequency r)).cos)).const_mul (r / Real.pi)
  rw [hcoef]
  simp only [Function.comp_apply, id_eq, mul_one, hroot] at hd
  exact hd

private lemma oscillating_trajectory {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    trajectory (oscillatingState r) (oscillatingControl r) := by
  refine ⟨oscillatingState_continuous r, by simp [oscillatingState], ?_, ?_⟩
  · intro t _
    obtain ⟨hn, hu⟩ := oscillatingState_bounds hr t
    exact ⟨hn, hu.trans hr₁.le⟩
  · have hf : 0 < frequency r := div_pos Real.pi_pos (mul_pos (by norm_num) hr)
    have hcount := Set.countable_range (fun n : ℤ => (n : ℝ) * Real.pi / frequency r)
    filter_upwards [ae_restrict_of_ae (hcount.ae_notMem volume)] with t ht
    have hs : Real.sin (frequency r * t) ≠ 0 := by
      intro he
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp he
      apply ht
      exact ⟨n, (div_eq_iff hf.ne').2 (hn.trans (mul_comm _ _))⟩
    refine ⟨?_, oscillatingState_deriv hr hs⟩
    rcases oscillatingControl_values r t with he | he <;> rw [he] <;> norm_num

private lemma oscillating_bangBang (r : ℝ) : bangBang (oscillatingControl r) :=
  Eventually.of_forall (oscillatingControl_values r)

private lemma oscillating_performance_bound {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    performance (oscillatingState r) ≤ ENNReal.ofReal (1 / (1 - r ^ 2)) := by
  apply performance_bound (oscillatingState_continuous r) hr.le hr₁
  intro t _
  obtain ⟨hn, hu⟩ := oscillatingState_bounds hr t
  rwa [abs_of_nonneg hn]

private lemma exists_small_oscillation {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 / (1 - r ^ 2) ≤ 1 + ε := by
  let r := min (1 / 2 : ℝ) (ε / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hε)
  have hhalf : r ≤ 1 / 2 := min_le_left _ _
  have hr₁ : r < 1 := hhalf.trans_lt (by norm_num)
  have hsq : r ^ 2 ≤ r := by nlinarith
  have hd : 0 < 1 - r ^ 2 := by linarith
  have hprod : r ^ 2 ≤ ε * (1 - r ^ 2) := calc
    r ^ 2 ≤ r := hsq
    _ ≤ ε / 2 := min_le_right _ _
    _ = ε * (1 / 2) := by ring
    _ ≤ ε * (1 - r ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  refine ⟨r, hr, hr₁, (div_le_iff₀ hd).2 ?_⟩
  nlinarith only [hprod]

theorem OMA.solution : type_of% @OMA.S_mo_295591.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    exact ⟨by simp [stateY, accumulation], fun t => ⟨Real.exp_pos _, stateY_deriv hX t⟩,
      fun _ ht h => stateY_le_one hX ht h⟩
  · intro X hX
    exact ⟨performance_ge_one X, performance_eq_one hX⟩
  · intro X u h
    exact ⟨control_eq_half h, bangBang_cost_gt_one h⟩
  · refine ⟨⟨continuous_const, rfl, ?_, ?_⟩, (performance_eq_one continuous_const).2 ?_⟩
    · intro t _
      norm_num
    · apply Eventually.of_forall
      intro t
      refine ⟨by norm_num, ?_⟩
      simpa using hasDerivAt_const t (0 : ℝ)
    · exact fun _ _ => rfl
  · exact fun _ _ => performance_bound
  · intro r hr hr₁
    have htraj := oscillating_trajectory hr hr₁
    have hb := oscillating_bangBang r
    exact ⟨htraj, hb, bangBang_cost_gt_one htraj hb, oscillating_performance_bound hr hr₁⟩
  · intro ε hε
    obtain ⟨r, hr, hr₁, hbound⟩ := exists_small_oscillation hε
    have htraj := oscillating_trajectory hr hr₁
    have hb := oscillating_bangBang r
    exact ⟨oscillatingState r, oscillatingControl r, htraj, hb, bangBang_cost_gt_one htraj hb,
      (oscillating_performance_bound hr hr₁).trans (ENNReal.ofReal_le_ofReal hbound)⟩
