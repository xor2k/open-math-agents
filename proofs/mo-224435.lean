import OMAStatements.S_mo_224435

/-!
Derivative evaluation at zero is continuous in the first-order supremum norm.
Smooth tests with shrinking support and uniformly bounded first derivatives have
vanishing pairings with integrable coefficients, even when their derivatives at zero equal one.
-/

open Filter MeasureTheory OMA.S_mo_224435
open scoped Distributions Topology

private lemma jet_snd_apply (φ : Tests) (x : ℝ) : (jet φ).2 x = deriv φ x := by
  change (TestFunction.toBoundedContinuousFunctionCLM ℝ
    (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : Tests)) x = deriv φ x
  simp [TestFunction.toBoundedContinuousFunctionCLM_apply,
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]

private noncomputable def derivativeAtZero : W0 →L[ℝ] ℝ :=
  ((BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp
    (ContinuousLinearMap.snd ℝ Bounded Bounded)).comp W0.subtypeL

-- adapted from `ev_apply` in proofs/mo-462860.lean
private lemma derivativeAtZero_apply (φ : Tests) :
    derivativeAtZero (testInW0 φ) = deriv φ 0 :=
  jet_snd_apply φ 0

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def profile : Tests where
  toFun x := x * bump x
  contDiff' := contDiff_id.mul bump.contDiff
  hasCompactSupport' := bump.hasCompactSupport.mul_left (f := id)
  tsupport_subset' := by simp

private lemma deriv_profile_zero : deriv profile 0 = 1 := by
  have hb : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  change deriv (fun x : ℝ => x * bump x) 0 = 1
  rw [deriv_fun_mul differentiableAt_fun_id
    ((bump.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt]
  simp [hb]

private noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma one_le_scale (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private lemma scale_ne_zero (n : ℕ) : scale n ≠ 0 :=
  (zero_lt_one.trans_le (one_le_scale n)).ne'

private noncomputable def shrunk (n : ℕ) : Tests where
  toFun x := (scale n)⁻¹ * profile (scale n * x)
  contDiff' :=
    contDiff_const.mul
      (profile.contDiff.comp ((contDiff_const (c := scale n)).mul contDiff_id))
  hasCompactSupport' :=
    (profile.hasCompactSupport.comp_smul (scale_ne_zero n)).mul_left
      (f := fun _ => (scale n)⁻¹)
  tsupport_subset' := by simp

private lemma deriv_shrunk (n : ℕ) (x : ℝ) :
    deriv (shrunk n) x = deriv profile (scale n * x) := by
  change deriv (fun y : ℝ => (scale n)⁻¹ * profile (scale n * y)) x = _
  rw [deriv_const_mul_field, deriv_comp_mul_left]
  simp [smul_eq_mul, scale_ne_zero n]

private lemma eventually_outside_profile {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ n in atTop, scale n * x ∉ tsupport (profile : ℝ → ℝ) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * |x|) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (abs_pos.mpr hx)).2 tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually_gt_atTop (2 : ℝ)] with n hn
  intro hnmem
  have hb : scale n * x ∈ tsupport (bump : ℝ → ℝ) :=
    tsupport_mul_subset_right (f := id) hnmem
  rw [bump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
    abs_of_nonneg (zero_le_one.trans (one_le_scale n))] at hb
  change scale n * |x| ≤ 2 at hb
  change (2 : ℝ) < (n : ℝ) * |x| at hn
  dsimp [scale] at hb
  nlinarith [abs_nonneg x]

private lemma tendsto_integral_mul_zero {f : ℝ → ℝ} (hf : Integrable f)
    {u : ℕ → ℝ → ℝ} (hu : ∀ n, Continuous (u n)) {C : ℝ}
    (hC : ∀ n x, ‖u n x‖ ≤ C)
    (hzero : ∀ x ≠ 0, ∀ᶠ n in atTop, u n x = 0) :
    Tendsto (fun n => ∫ x, f x * u n x) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (F := fun n x => f x * u n x) (f := fun _ => (0 : ℝ)) (fun x => ‖f x‖ * C)
    (fun n => hf.aestronglyMeasurable.mul (hu n).aestronglyMeasurable)
    (hf.norm.mul_const C)
    (fun n => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg _))
    (by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hzero x hx] with n hn
      simp [hn])
  simpa only [integral_zero] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224435.main) := by
  intro h
  obtain ⟨f, g, hf, hg, hrep⟩ := h derivativeAtZero
  let b : Bounded × Bounded := jet profile
  have hφ : Tendsto (fun n => ∫ x, f x * shrunk n x) atTop (𝓝 0) := by
    refine tendsto_integral_mul_zero hf (fun n => (shrunk n).continuous)
      (C := ‖b.1‖) (fun n x => ?_) (fun x hx => ?_)
    · change ‖(scale n)⁻¹ * profile (scale n * x)‖ ≤ _
      rw [norm_mul]
      have hscale : ‖(scale n)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (one_le_scale n))]
        exact inv_le_one_of_one_le₀ (one_le_scale n)
      exact (mul_le_of_le_one_left (norm_nonneg _) hscale).trans
        (b.1.norm_coe_le_norm (scale n * x))
    · filter_upwards [eventually_outside_profile hx] with n hn
      change (scale n)⁻¹ * profile (scale n * x) = 0
      rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hdφ : Tendsto (fun n => ∫ x, g x * deriv (shrunk n) x) atTop (𝓝 0) := by
    refine tendsto_integral_mul_zero hg (fun n => (shrunk n).contDiff.continuous_deriv (by simp))
      (C := ‖b.2‖) (fun n x => ?_) (fun x hx => ?_)
    · rw [deriv_shrunk]
      simpa only [b, jet_snd_apply] using b.2.norm_coe_le_norm (scale n * x)
    · filter_upwards [eventually_outside_profile hx] with n hn
      rw [deriv_shrunk, deriv_of_notMem_tsupport hn]
  have hlimit := hφ.sub hdφ
  have hconst : (fun n => (∫ x, f x * shrunk n x) - ∫ x, g x * deriv (shrunk n) x) =
      fun _ : ℕ => (1 : ℝ) := by
    funext n
    rw [← hrep, derivativeAtZero_apply, deriv_shrunk, mul_zero, deriv_profile_zero]
  rw [hconst, sub_zero] at hlimit
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlimit)
