import OMAStatements.S_arxiv_2408_04513
open OMA.S_arxiv_2408_04513 MeasureTheory Set Real Filter
open scoped ContDiff Topology

namespace StepProof

private lemma localConst {s : Set (Space 1)} (u : Fields s)
    (hu : (fun x => u x) =ᵐ[volume.restrict s] (fun _ => 1)) : Solenoidal u := by
  intro φ hd hc hs
  let e : Space 1 := Pi.single 0 1
  have hi : Integrable (fun x => fderiv ℝ φ x e) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hd.continuous_fderiv (by simp)).clm_apply continuous_const
    · exact (hc.fderiv ℝ).comp_left (g := fun L => L e) rfl
  calc
    _ = ∫ x in s, fderiv ℝ φ x e := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      simp [pairing, hx, e]
    _ = ∫ x, fderiv ℝ φ x e := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]
      rfl
    _ = 0 := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := fun _ => (1 : ℝ)) (g := φ) (v := e)
        (by simp) (by simpa using hi)
        (by simpa using hd.continuous.integrable_of_hasCompactSupport hc)
        (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable (by simp) x)
      simpa using h

private noncomputable def D := deriv smoothTransition

private lemma smooth : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff

private lemma dc : Continuous D := smooth.continuous_deriv (by simp)

private lemma dz (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) : D x = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with h|h
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds h).mono fun _ ht => smoothTransition.zero_of_nonpos (le_of_lt ht)
    exact he.deriv_eq.trans (deriv_const _ _)
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds h).mono fun _ ht => smoothTransition.one_of_one_le (le_of_lt ht)
    exact he.deriv_eq.trans (deriv_const _ _)

private lemma dcompact : HasCompactSupport D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun x hx => by_contra fun h => hx (dz x h)

private lemma dint : (∫ x : Space 1, D (x 0)) = 1 := by
  refine ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp' D).trans ?_
  have h := integral_of_hasDerivAt_of_tendsto
    (fun x => (smooth.differentiable (by simp) x).hasDerivAt)
    (dc.integrable_of_hasCompactSupport dcompact)
    (show Tendsto smoothTransition atBot (𝓝 0) from
      tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun _ h =>
        (smoothTransition.zero_of_nonpos h).symm))
    (show Tendsto smoothTransition atTop (𝓝 1) from
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ h =>
        (smoothTransition.one_of_one_le h).symm))
  simpa [D] using h

private lemma test (a : ℝ) (ha : 0 < a)
    (v : Fields (univ : Set (Space 1))) (hv : Solenoidal v) :
    (∫ x, v x 0 * (D (x 0) - D (a * x 0) * a)) = 0 := by
  let p : Space 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let f := fun t : ℝ => smoothTransition t - smoothTransition (a * t)
  have hc : HasCompactSupport (f ∘ p) := by
    let M := max 1 (1 / a)
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : Space 1)) (b := fun _ => M))
    intro x hx
    change smoothTransition (x 0) - smoothTransition (a * x 0) ≠ 0 at hx
    constructor
    · intro i
      fin_cases i
      change 0 ≤ x 0
      by_contra! h
      exact hx (sub_eq_zero.mpr ((smoothTransition.zero_of_nonpos h.le).trans
        (smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h.le)).symm))
    · intro i
      fin_cases i
      change x 0 ≤ M
      by_contra! h
      have h1 : 1 ≤ x 0 := (le_max_left _ _).trans h.le
      have h2 : 1 ≤ a * x 0 := by
        rw [mul_comm]
        exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans h.le)
      exact hx (sub_eq_zero.mpr ((smoothTransition.one_of_one_le h1).trans
        (smoothTransition.one_of_one_le h2).symm))
  have hd : ContDiff ℝ ∞ f :=
    smooth.sub (smooth.comp (contDiff_const.mul contDiff_id))
  have H := hv (f ∘ p) (hd.comp p.contDiff) hc (subset_univ _)
  rw [setIntegral_univ] at H
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) H
  have hD (t : ℝ) : HasDerivAt smoothTransition (D t) t :=
    (smooth.differentiable (by simp) t).hasDerivAt
  have hf : HasDerivAt f (D (p x) - D (a * p x) * a) (p x) := by
    exact (hD _).sub ((hD _).comp _ (by simpa using (hasDerivAt_id' (p x)).const_mul a))
  simp [pairing, (hf.comp_hasFDerivAt x p.hasFDerivAt).fderiv, p]

end StepProof

open StepProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_04513.main) := by
  intro H
  let s := Metric.ball (0 : Space 1) 2
  obtain ⟨E, hE, hS⟩ := H 1 (by decide) s
    ⟨0, Metric.mem_ball_self (by norm_num)⟩ Metric.isOpen_ball
    Metric.isBounded_ball (convex_ball _ _)
  haveI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : MemLp (fun _ : Space 1 => (1 : Space 1)) 1 (volume.restrict s) :=
    memLp_const _
  let u : Fields s := hm.toLp _
  let v := E u
  have hu : (fun x => u x) =ᵐ[volume.restrict s] (fun _ => 1) := hm.coeFn_toLp
  have hv : Solenoidal v := hS u (localConst u hu)
  have hi : Integrable (fun x => v x 0) := by
    have h := (memLp_one_iff_integrable.mp (Lp.memLp v)).eval 0
    exact h.mono_measure (by rw [Measure.restrict_univ])
  have hz (x : Space 1) (hx : x ∉ s) : D (x 0) = 0 := by
    apply dz
    intro ht
    apply hx
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
    intro i
    fin_cases i
    change ‖x 0‖ < 2
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by norm_num)
  have h1 : (∫ x, v x 0 * D (x 0)) = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)
      (fun x hx => mul_eq_zero_of_right _ (hz x hx)), ← dint,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply integral_congr_ae
    filter_upwards [(hE u).trans hu] with x hx
    change v x = 1 at hx
    simp [hx]
  obtain ⟨C, hC⟩ := dcompact.exists_bound_of_continuous dc
  let B := ∫ x, ‖v x 0‖ * C
  have hB : 0 ≤ B := integral_nonneg fun x =>
    mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
  let a := (B + 1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hg (b : ℝ) : Integrable (fun x => v x 0 * D (b * x 0)) :=
    hi.mul_bdd (dc.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable
      (Eventually.of_forall fun x => hC _)
  have h0 := test a ha v hv
  simp only [mul_sub, ← mul_assoc] at h0
  have hi1 : Integrable (fun x => v x 0 * D (x 0)) := by simpa using hg 1
  rw [integral_sub hi1 ((hg a).mul_const a), h1, integral_mul_const,
    sub_eq_zero] at h0
  have he := (eq_div_iff ha.ne').mpr h0.symm
  have hb : ‖∫ x, v x 0 * D (a * x 0)‖ ≤ B := by
    apply norm_integral_le_of_norm_le (hi.norm.mul_const C)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  rw [he, one_div, show a⁻¹ = B + 1 by simp [a], Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hb
  linarith
