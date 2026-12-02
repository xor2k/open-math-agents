import OMAStatements.S_mo_413854

open scoped ContDiff
open Set Filter Topology MeasureTheory
open OMA.S_mo_413854

namespace OMA.Mo413854

private lemma smooth_deriv {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (deriv f) (Ioi 0) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hf).2

private lemma diffAt_positive {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ f r :=
  (hf.differentiableOn (by simp) r hr).differentiableAt (Ioi_mem_nhds hr)

private lemma smooth_power (t : ℝ) : ContDiffOn ℝ ∞ (fun r : ℝ => r ^ t) (Ioi 0) := by
  intro r hr
  exact (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hr)).contDiffWithinAt

private lemma deriv_eq_zero_of_locally_const {f : ℝ → ℝ} {r c : ℝ}
    (h : f =ᶠ[𝓝 r] fun _ => c) : deriv f r = 0 := by
  rw [h.deriv_eq, deriv_const]

private noncomputable def logCutoff (L r : ℝ) : ℝ :=
  -Real.smoothTransition (-Real.log r / L - 1)

private lemma smooth_logCutoff (L : ℝ) : ContDiffOn ℝ ∞ (logCutoff L) (Ioi 0) := by
  intro r hr
  have hl : ContDiffAt ℝ ∞ Real.log r := Real.contDiffAt_log.mpr (ne_of_gt hr)
  exact ((Real.smoothTransition.contDiff.contDiffAt.comp r
    ((hl.neg.div_const L).sub contDiffAt_const)).neg).contDiffWithinAt

private lemma logCutoff_eq_neg_one {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h : r ≤ Real.exp (-2 * L)) : logCutoff L r = -1 := by
  have hlog := (Real.log_le_log hr h).trans_eq (Real.log_exp _)
  have hz : 1 ≤ -Real.log r / L - 1 := by
    have hd : (2 : ℝ) ≤ -Real.log r / L := (le_div_iff₀ hL).2 (by linarith)
    linarith
  rw [logCutoff, Real.smoothTransition.one_of_one_le hz]

private lemma logCutoff_eq_zero {L r : ℝ} (hL : 0 < L) (h : Real.exp (-L) ≤ r) :
    logCutoff L r = 0 := by
  have hlog := (Real.log_exp (-L)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)
  have hz : -Real.log r / L - 1 ≤ 0 := by
    have hd : -Real.log r / L ≤ 1 := (div_le_iff₀ hL).2 (by linarith)
    linarith
  rw [logCutoff, Real.smoothTransition.zero_of_nonpos hz, neg_zero]

private lemma abs_logCutoff_le_one (L r : ℝ) : |logCutoff L r| ≤ 1 := by
  rw [logCutoff, abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma exists_transition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    Real.smoothTransition.contDiff.continuous_deriv_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (by simpa only [Real.norm_eq_abs] using hC x hx :
      |deriv Real.smoothTransition x| ≤ C).trans (le_max_left _ _)
  · have hd : deriv Real.smoothTransition x = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · apply deriv_eq_zero_of_locally_const (c := 0)
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      · apply deriv_eq_zero_of_locally_const (c := 1)
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
    simp [hd]

private lemma abs_deriv_logCutoff_le {L C : ℝ} (hL : 0 < L)
    (hC : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C) {r : ℝ} (hr : 0 < r) :
    |deriv (logCutoff L) r| ≤ C / L / r := by
  let z : ℝ → ℝ := fun x => -Real.log x / L - 1
  have hz : HasDerivAt z (-r⁻¹ / L) r :=
    ((Real.hasDerivAt_log hr.ne').neg.div_const L).sub_const 1
  have ht : DifferentiableAt ℝ Real.smoothTransition (z r) :=
    Real.smoothTransition.contDiff.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) _
  have he : deriv (logCutoff L) r = -(deriv Real.smoothTransition (z r) * (-r⁻¹ / L)) :=
    ((ht.hasDerivAt.comp r hz).neg).deriv
  rw [he, abs_neg, abs_mul, abs_div, abs_neg, abs_of_nonneg (inv_nonneg.mpr hr.le),
    abs_of_pos hL]
  calc
    |deriv Real.smoothTransition (z r)| * (r⁻¹ / L) ≤ C * (r⁻¹ / L) :=
      mul_le_mul_of_nonneg_right (hC _) (by positivity)
    _ = C / L / r := by ring

/- The energy identity from MathOverflow 413854 follows by factoring out the solution r^t. -/
private lemma weighted_identity {t m : ℝ} (hm : t * (t - 1) = m) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    (g r * r ^ t) * opA m (fun x => g x * x ^ t) r =
      (deriv g r) ^ 2 * (r ^ t) ^ 2 -
        deriv (fun x => g x * deriv g x * (x ^ t) ^ 2) r := by
  have hg₀ := (diffAt_positive hg hr).hasDerivAt
  have hg₁ := (diffAt_positive (smooth_deriv hg) hr).hasDerivAt
  have hp := Real.hasDerivAt_rpow_const (p := t) (Or.inl hr.ne')
  have hp₁ := Real.hasDerivAt_rpow_const (p := t - 1) (Or.inl hr.ne')
  have hd := (hg₁.mul hp).add (hg₀.mul (hp₁.const_mul t))
  have he : deriv (fun x => g x * x ^ t) =ᶠ[𝓝 r]
      fun x => deriv g x * x ^ t + g x * (t * x ^ (t - 1)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((diffAt_positive hg hx).hasDerivAt.mul
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx)))).deriv
  have hf := ((hg₀.mul hg₁).mul (hp.pow 2)).deriv
  change deriv (fun x => g x * deriv g x * (x ^ t) ^ 2) r = _ at hf
  rw [opA, (hd.congr_of_eventuallyEq he).deriv, hf, ← hm,
    Real.rpow_sub_one hr.ne' (t - 1), Real.rpow_sub_one hr.ne' t]
  norm_num [Pi.mul_apply, Pi.pow_apply]
  field_simp [hr.ne']
  ring

private lemma deriv_logCutoff_eq_zero_left {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (h : r < Real.exp (-2 * L)) : deriv (logCutoff L) r = 0 := by
  apply deriv_eq_zero_of_locally_const (c := -1)
  filter_upwards [Ioo_mem_nhds hr h] with x hx
  exact logCutoff_eq_neg_one hL hx.1 hx.2.le

private lemma deriv_logCutoff_eq_zero_right {L r : ℝ} (hL : 0 < L)
    (h : Real.exp (-L) < r) : deriv (logCutoff L) r = 0 := by
  apply deriv_eq_zero_of_locally_const (c := 0)
  filter_upwards [Ioi_mem_nhds h] with x hx
  exact logCutoff_eq_zero hL hx.le

private lemma squared_error {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) :
    let f := fun r : ℝ => (logCutoff L r * r ^ t) ^ 2
    IntegrableOn f (Ioi 0) ∧
      0 ≤ (∫ r in Ioi 0, f r) ∧ (∫ r in Ioi 0, f r) ≤ Real.exp (-L) := by
  intro f
  let b := Real.exp (-L)
  have hb : 0 < b := Real.exp_pos _
  have hb₁ : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs : Ioc 0 b ⊆ Ioi 0 := fun _ hx => hx.1
  have hcont : ContinuousOn f (Ioc 0 b) :=
    (((smooth_logCutoff L).mul (smooth_power t)).continuousOn.pow 2).mono hs
  have hbound (r : ℝ) (hr : r ∈ Ioc 0 b) : f r ≤ 1 := by
    have hp := Real.rpow_nonneg hr.1.le t
    have hp₁ := Real.rpow_le_one hr.1.le (hr.2.trans hb₁) ht
    have habs : |logCutoff L r * r ^ t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hp]
      simpa only [one_mul] using mul_le_mul (abs_logCutoff_le_one L r) hp₁ hp zero_le_one
    simpa [f] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 b) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hfi : IntegrableOn f (Ioc 0 b) := by
    refine hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound r hr
  have hzero (r : ℝ) (hr : r ∈ Ioi 0 \ Ioc 0 b) : f r = 0 := by
    have hbr : b ≤ r := le_of_not_ge (fun h => hr.2 ⟨hr.1, h⟩)
    simp [f, logCutoff_eq_zero hL hbr]
  refine ⟨hfi.of_forall_sdiff_eq_zero measurableSet_Ioi hzero,
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _), ?_⟩
  calc
    (∫ r in Ioi 0, f r) = ∫ r in Ioc 0 b, f r :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs hzero
    _ ≤ ∫ _ in Ioc 0 b, (1 : ℝ) := setIntegral_mono_on hfi hconst measurableSet_Ioc hbound
    _ = Real.exp (-L) := by rw [← intervalIntegral.integral_of_le hb.le]; simp [b]

private lemma energy_error {L t m C : ℝ} (hL : 0 < L) (ht : 1 / 2 ≤ t)
    (hm : t * (t - 1) = m) (hC : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C) :
    let w := fun r : ℝ => logCutoff L r * r ^ t
    let q := fun r : ℝ => w r * opA m w r
    IntegrableOn q (Ioi 0) ∧
      0 ≤ (∫ r in Ioi 0, q r) ∧ (∫ r in Ioi 0, q r) ≤ 3 * C ^ 2 / L := by
  intro w q
  let a := Real.exp (-3 * L)
  let g := logCutoff L
  let d := fun r : ℝ => (deriv g r) ^ 2 * (r ^ t) ^ 2
  let F := fun r : ℝ => g r * deriv g r * (r ^ t) ^ 2
  have ha : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha₂ : a < Real.exp (-2 * L) := Real.exp_lt_exp.mpr (by linarith)
  have hb₁ : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Icc a 1 ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := smooth_logCutoff L
  have hd : ContinuousOn d (Ioi 0) :=
    ((smooth_deriv hg).continuousOn.pow 2).mul ((smooth_power t).continuousOn.pow 2)
  have hF : ContDiffOn ℝ ∞ F (Ioi 0) := (hg.mul (smooth_deriv hg)).mul ((smooth_power t).pow 2)
  have hF' : ContinuousOn (deriv F) (Ioi 0) := (smooth_deriv hF).continuousOn
  have hid : EqOn q (fun r => d r - deriv F r) (Ioi 0) :=
    fun _ hr => weighted_identity hm hg hr
  have hq : ContinuousOn q (Ioi 0) := (hd.sub hF').congr hid
  have hdi : IntegrableOn d (Icc a 1) := (hd.mono hs).integrableOn_Icc
  have hFi : IntegrableOn (deriv F) (Icc a 1) := (hF'.mono hs).integrableOn_Icc
  have hqi : IntegrableOn q (Icc a 1) := (hq.mono hs).integrableOn_Icc
  have hzero (r : ℝ) (hr : r ∈ Ioi 0 \ Icc a 1) : q r = 0 := by
    have hr₀ : 0 < r := hr.1
    have hr' : r < a ∨ 1 < r := by simpa only [mem_Icc, not_and_or, not_le] using hr.2
    rcases hr' with h | h
    · have hsmall := h.trans ha₂
      have hF₀ : deriv F r = 0 := by
        apply deriv_eq_zero_of_locally_const (c := 0)
        filter_upwards [Ioo_mem_nhds hr₀ hsmall] with x hx
        simp [F, g, deriv_logCutoff_eq_zero_left hL hx.1 hx.2]
      simp [hid hr.1, d, g, deriv_logCutoff_eq_zero_left hL hr₀ hsmall, hF₀]
    · simp [q, w, logCutoff_eq_zero hL (hb₁.trans h).le]
  have hFT : (∫ r in Icc a 1, deriv F r) = 0 := by
    have hF₁ : ContDiffOn ℝ 1 F (Icc a 1) := (hF.mono hs).of_le (by simp)
    have hFa : F a = 0 := by simp [F, g, deriv_logCutoff_eq_zero_left hL ha ha₂]
    have hFb : F 1 = 0 := by simp [F, g, deriv_logCutoff_eq_zero_right hL hb₁]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc hF₁ ha₁, hFa, hFb, sub_zero]
  have henergy : (∫ r in Ioi 0, q r) = ∫ r in Icc a 1, d r := by
    calc
      (∫ r in Ioi 0, q r) = ∫ r in Icc a 1, q r :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs hzero
      _ = ∫ r in Icc a 1, (d r - deriv F r) :=
        setIntegral_congr_fun measurableSet_Icc (fun r hr => hid (hs hr))
      _ = ∫ r in Icc a 1, d r := by rw [integral_sub hdi hFi, hFT, sub_zero]
  refine ⟨hqi.of_forall_sdiff_eq_zero measurableSet_Ioi hzero, ?_, ?_⟩
  · rw [henergy]
    exact setIntegral_nonneg measurableSet_Icc (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · let B := (C / L) ^ 2
    have hBi : IntegrableOn (fun r : ℝ => B * r⁻¹) (Icc a 1) :=
      (continuousOn_const.mul (continuousOn_id.inv₀ (fun _ hr => (hs hr).ne'))).integrableOn_Icc
    have hpoint (r : ℝ) (hr : r ∈ Icc a 1) : d r ≤ B * r⁻¹ := by
      have hr₀ : 0 < r := hs hr
      have hp : (r ^ t) ^ 2 ≤ r := by
        rw [pow_two, ← Real.rpow_add hr₀]
        exact Real.rpow_le_self_of_le_one hr₀.le hr.2 (by linarith)
      have hd₂ : (deriv g r) ^ 2 ≤ (C / L / r) ^ 2 := by
        rw [← sq_abs (deriv g r)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_logCutoff_le hL hC hr₀) 2
      calc
        d r ≤ (C / L / r) ^ 2 * r := mul_le_mul hd₂ hp (sq_nonneg _) (sq_nonneg _)
        _ = B * r⁻¹ := by dsimp [B]; field_simp [hr₀.ne']
    calc
      (∫ r in Ioi 0, q r) = ∫ r in Icc a 1, d r := henergy
      _ ≤ ∫ r in Icc a 1, B * r⁻¹ := setIntegral_mono_on hdi hBi measurableSet_Icc hpoint
      _ = 3 * C ^ 2 / L := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁,
          intervalIntegral.integral_const_mul, integral_inv_of_pos ha zero_lt_one,
          Real.log_div one_ne_zero ha.ne', Real.log_one, show Real.log a = -3 * L from Real.log_exp _]
        dsimp [B]
        field_simp [hL.ne']
        ring

end OMA.Mo413854

open OMA.Mo413854 in
theorem OMA.solution : type_of% @OMA.S_mo_413854.main := by
  intro m hm χ hχ _ hχ₁ hχR
  let t := tplus m
  have ht : 1 / 2 ≤ t := by
    dsimp [t, tplus]
    linarith [Real.sqrt_nonneg (1 + 4 * m)]
  have htm : t * (t - 1) = m := by
    have h := Real.sq_sqrt (show 0 ≤ 1 + 4 * m by linarith)
    dsimp [t, tplus]
    nlinarith only [h]
  obtain ⟨R, hR⟩ := hχR
  obtain ⟨C, _, hC⟩ := exists_transition_deriv_bound
  let L (n : ℕ) : ℝ := (n : ℝ) + 1
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  let w (n : ℕ) (r : ℝ) := logCutoff (L n) r * r ^ t
  let u (n : ℕ) (r : ℝ) := χ r * r ^ t + w n r
  have herror (n : ℕ) (r : ℝ) : u n r - χ r * r ^ tplus m = w n r := by
    change χ r * r ^ t + w n r - χ r * r ^ t = w n r
    ring
  have hsq (n : ℕ) := squared_error (hL n) (show 0 ≤ t by linarith)
  have henergy (n : ℕ) := energy_error (hL n) ht htm hC
  refine ⟨u, ?_, ?_, ?_⟩
  · intro n
    have hu : ContDiffOn ℝ ∞ (u n) (Ioi 0) :=
      (hχ.mul (smooth_power t)).add ((smooth_logCutoff (L n)).mul (smooth_power t))
    have ha : Real.exp (-2 * L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hL n])
    have hb : Real.exp (-L n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hL n])
    refine ⟨hu, Real.exp (-2 * L n), max R 1, Real.exp_pos _, ha.trans (le_max_right _ _), ?_⟩
    intro r hr hr'
    rcases hr' with h | h
    · have hχr := hχ₁ r ⟨hr, h.le.trans ha⟩
      simp [u, w, hχr, logCutoff_eq_neg_one (hL n) hr h.le]
    · have hχr := hR r ((le_max_left R 1).trans h.le)
      have hwr := logCutoff_eq_zero (hL n) (hb.trans ((le_max_right R 1).trans h.le))
      simp [u, w, hχr, hwr]
  · intro n
    simp only [herror]
    exact ⟨(hsq n).1, (henergy n).1⟩
  · simp only [herror]
    have hLtop : Tendsto L atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun n => Real.exp (-L n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hLtop)
    have hfrac : Tendsto (fun n => 3 * C ^ 2 / L n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hLtop).const_mul (3 * C ^ 2)
    have hupper : Tendsto (fun n => Real.exp (-L n) + 3 * C ^ 2 / L n) atTop (𝓝 0) := by
      simpa only [add_zero] using hexp.add hfrac
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => add_nonneg (hsq n).2.1 (henergy n).2.1)
      (fun n => add_le_add (hsq n).2.2 (henergy n).2.2)
