import OMAStatements.S_mo_461639
open OMA.S_mo_461639
open Set Filter MeasureTheory
open scoped ContDiff

namespace OMA461639

def disk : Set ℂ := Metric.ball 0 1

noncomputable def slope (x : ℝ) : ℝ := (9 / 10) * (1 + x ^ 2 / 2)

noncomputable def radial (x : ℝ) : ℝ := Real.sqrt (19 / 100 + (81 / 400) * (3 * x ^ 4 + x ^ 6))

noncomputable def coeff (x : ℝ) : ℝ := radial x - slope x * x

noncomputable def data (z : ℂ) : ℝ :=
  (9 / 10) * (z.re + (1 / 6) * z.re ^ 3) +
    ((1 / 2) * (z.re ^ 2 + z.im ^ 2 - 1)) * coeff z.re

lemma smooth_coeff : ContDiff ℝ 1 coeff := by
  unfold coeff slope radial
  have hs : ContDiff ℝ 1 (fun x : ℝ => Real.sqrt (19 / 100 + (81 / 400) * (3 * x ^ 4 + x ^ 6))) := by
    apply ContDiff.sqrt
    · fun_prop
    · intro x
      positivity
  fun_prop

lemma smooth_data : ContDiff ℝ 1 data := by
  have hr : ContDiff ℝ 1 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hc : ContDiff ℝ 1 (fun z : ℂ => coeff z.re) := smooth_coeff.comp hr
  unfold data
  fun_prop

lemma gradient_data (z : ℂ) (hz : z.re ^ 2 + z.im ^ 2 = 1) :
    gradient data z = (slope z.re : ℂ) + (coeff z.re : ℂ) * z := by
  apply HasGradientAt.gradient
  have htarget : HasFDerivAt data
      ((InnerProductSpace.toDual ℝ ℂ) ((slope z.re : ℂ) + (coeff z.re : ℂ) * z)) z := by
    have hr := Complex.reCLM.hasFDerivAt (x := z)
    have hi := Complex.imCLM.hasFDerivAt (x := z)
    have hc : DifferentiableAt ℝ (fun w : ℂ => coeff w.re) z :=
      (smooth_coeff.differentiable (by decide)).differentiableAt.comp z hr.differentiableAt
    have h := (hr.add ((hr.pow 3).const_mul (1/6))).const_mul (9/10)
    have h' := (((hr.pow 2).add (hi.pow 2)).sub_const 1).const_mul (1/2)
    have hh := h.add (h'.mul hc.hasFDerivAt)
    apply hh.congr_fderiv
    ext w
    simp [InnerProductSpace.toDual_apply_apply, Complex.inner, Complex.mul_re, Complex.mul_im,
      Complex.reCLM_apply, Complex.imCLM_apply, hz]
    unfold slope
    ring
  simpa using htarget.hasGradientAt

noncomputable def walk := circleMap 0 1

lemma walk_re (t : ℝ) : (walk t).re = Real.cos t := by
  simp only [walk, circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma walk_im (t : ℝ) : (walk t).im = Real.sin t := by
  simp only [walk, circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

lemma walk_norm (t : ℝ) : ‖walk t‖ = 1 := by
  simp [walk, norm_circleMap_zero]

lemma walk_periodic : Function.Periodic walk (2 * Real.pi) := periodic_circleMap 0 1

lemma walk_image (a : ℝ) : walk '' Icc a (a + 2 * Real.pi) = frontier disk := by
  rw [walk_periodic.image_Icc Real.two_pi_pos, disk, frontier_ball 0 (by norm_num)]
  simp [walk, range_circleMap]

lemma center_mem : (0 : ℂ) ∈ disk := by simp [disk]

lemma walk_smooth : PiecewiseSmoothCircuit walk := by
  have hd : ContDiff ℝ ∞ walk := contDiff_circleMap 0 1
  refine ⟨hd.continuous.continuousOn, ?_, 1, (fun i => (i.val : ℝ) * (2 * Real.pi)),
    by decide, ?_, by simp, by simp, ?_⟩
  · simpa using (walk_periodic 0).symm
  · intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.two_pi_pos
  · intro i
    refine ⟨hd.contDiffOn, fun t _ => ?_⟩
    change deriv (circleMap 0 1) t ≠ 0
    rw [(hasDerivAt_circleMap 0 1 t).deriv]
    exact mul_ne_zero (fun h => by simpa [walk, h] using walk_norm t) Complex.I_ne_zero

lemma walk_turn : OneTurnAround walk 0 := by
  refine ⟨id, continuous_id.continuousOn, ?_, fun t _ => ⟨?_, ?_⟩⟩
  · simp [abs_of_pos Real.two_pi_pos]
  · intro h
    simpa [h] using walk_norm t
  · rw [sub_zero, walk_norm]
    rfl

noncomputable def phase (t : ℝ) : ℝ := t + Real.arcsin (-slope (Real.cos t) * Real.sin t)

lemma phase_cont : Continuous phase := by
  unfold phase slope
  fun_prop

lemma phase_end : phase (2 * Real.pi) = phase 0 + 2 * Real.pi := by
  simp [phase, Real.cos_two_pi, Real.sin_two_pi]

lemma trace_eq (t : ℝ) : gradient data (walk t) = walk (phase t) := by
  have htr := Real.sin_sq_add_cos_sq t
  have hs : 1 - (-slope (Real.cos t) * Real.sin t) ^ 2 =
      19 / 100 + (81 / 400) * (3 * Real.cos t ^ 4 + Real.cos t ^ 6) := by
    unfold slope
    calc
      _ = 1 - ((9 / 10) * (1 + Real.cos t ^ 2 / 2)) ^ 2 * (1 - Real.cos t ^ 2) := by
        rw [← show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith]
        ring
      _ = _ := by ring
  have hp : 0 < 19 / 100 + (81 / 400) * (3 * Real.cos t ^ 4 + Real.cos t ^ 6) := by positivity
  have hsin : Real.sin (Real.arcsin (-slope (Real.cos t) * Real.sin t)) =
      -slope (Real.cos t) * Real.sin t := by
    apply Real.sin_arcsin <;> nlinarith [sq_nonneg (-slope (Real.cos t) * Real.sin t + 1),
      sq_nonneg (-slope (Real.cos t) * Real.sin t - 1)]
  have hcos : Real.cos (Real.arcsin (-slope (Real.cos t) * Real.sin t)) = radial (Real.cos t) := by
    rw [Real.cos_arcsin, hs, radial]
  rw [gradient_data _ (by rw [walk_re, walk_im]; linarith)]
  apply Complex.ext
  · rw [phase, walk_re (t + _), Real.cos_add, hcos, hsin]
    simp only [coeff, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      walk_re, walk_im, zero_mul, sub_zero]
    linear_combination -slope (Real.cos t) * htr
  · rw [phase, walk_im (t + _), Real.sin_add, hcos, hsin]
    simp only [coeff, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      walk_re, walk_im, zero_mul, add_zero, zero_add]
    ring

lemma trace_image : (gradient data ∘ walk) '' Icc 0 (2 * Real.pi) = frontier disk := by
  rw [← walk_image (phase 0)]
  apply Subset.antisymm
  · rw [walk_periodic.image_Icc Real.two_pi_pos]
    rintro z ⟨t, _, rfl⟩
    exact ⟨phase t, (trace_eq t).symm⟩
  · rintro z ⟨u, hu, rfl⟩
    rw [← phase_end] at hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc Real.two_pi_pos.le phase_cont.continuousOn hu
    exact ⟨t, ht, trace_eq t⟩

lemma trace_turn : OneTurnAround (gradient data ∘ walk) 0 := by
  refine ⟨phase, phase_cont.continuousOn, ?_, fun t _ => ?_⟩
  · rw [phase_end]
    rw [show phase 0 + 2 * Real.pi - phase 0 = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
  · change gradient data (walk t) ≠ 0 ∧
      circleMap 0 ‖gradient data (walk t) - 0‖ (phase t) = gradient data (walk t)
    rw [trace_eq]
    constructor
    · intro h
      simpa [h] using walk_norm (phase t)
    · rw [sub_zero, walk_norm]
      rfl

lemma interior_bound (f : ℂ → ℝ) (hf : Continuous f) (hl : LocallyLipschitzOn disk f)
    (hg : ∀ z ∈ disk, ∀ p, HasGradientAt f p z → p ∈ closure disk)
    (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) (hab : a ≤ b) :
    f (b : ℂ) - f (a : ℂ) ≤ b - a := by
  let m := max |a| |b|
  let R := (m + 1) / 2
  have hm : m < 1 := max_lt ha hb
  have hmR : m < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  let s := Metric.closedBall (0 : ℂ) R
  have hs : s ⊆ disk := fun x hx => lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hR
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : ℂ) R) (hl.mono hs)
  obtain ⟨F, hF, heq⟩ := hK.extend_real
  have ae_diff : ∀ᵐ z : ℂ, DifferentiableAt ℝ F z := hF.ae_differentiableAt
  have hae : ∀ᵐ v : ℂ, ∀ᵐ t : ℝ, DifferentiableAt ℝ F (v + (t : ℂ)) := by
    apply (Measure.ae_ae_comm ?_).mpr
    · exact Filter.Eventually.of_forall (fun t : ℝ =>
        (quasiMeasurePreserving_add_right volume (t : ℂ)).ae ae_diff)
    · apply (measurableSet_of_differentiableAt ℝ F).preimage
      exact measurable_fst.add (Complex.continuous_ofReal.measurable.comp measurable_snd)
  let U := Metric.ball (0 : ℂ) (R - m)
  have hinside : ∀ v ∈ U, ∀ t ∈ Icc a b, v + (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    intro v hv t ht
    have hv' : ‖v‖ < R - m := by simpa [U, dist_zero_right] using hv
    have ht' : |t| ≤ m := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · exact le_trans (neg_le.mpr (le_trans (neg_le_abs a) (le_max_left _ _))) ht.1
      · exact ht.2.trans ((le_abs_self b).trans (le_max_right _ _))
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖v + (t : ℂ)‖ ≤ ‖v‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ < R := by rw [Complex.norm_real]; change ‖v‖ + |t| < R; linarith
  have hshift : ∀ᵐ v : ℂ, v ∈ U →
      f (v + (b : ℂ)) - f (v + (a : ℂ)) ≤ b - a := by
    filter_upwards [hae] with v hv hvU
    let L : ℝ → ℂ := fun t => v + (t : ℂ)
    have hL : LipschitzWith 1 L := by
      apply Isometry.lipschitz
      exact (isometry_add_left v).comp Complex.isometry_ofReal
    have hac : AbsolutelyContinuousOnInterval (F ∘ L) a b :=
      (hF.comp hL).lipschitzOnWith.absolutelyContinuousOnInterval
    have hder : ∀ᵐ t ∂(volume.restrict (Icc a b)), deriv (F ∘ L) t ≤ 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hv] with t ht htI
      have hin := hinside v hvU t htI
      have hn : ∀ᶠ w in nhds (L t), w ∈ s := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hin] with w hw
        exact Metric.ball_subset_closedBall hw
      have H := ht.hasFDerivAt.hasGradientAt
      have Hf := (ht.hasFDerivAt.congr_of_eventuallyEq
        (hn.mono fun w hw => heq hw)).hasGradientAt
      have hp := hg (L t) (hs (Metric.ball_subset_closedBall hin)) _ Hf
      have hp' : ‖((InnerProductSpace.toDual ℝ ℂ).symm (fderiv ℝ F (L t)))‖ ≤ 1 := by
        simpa [disk, closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0),
          Metric.mem_closedBall, dist_zero_right] using hp
      have hline : HasDerivAt L (1 : ℂ) t := by
        simpa [L] using ((Complex.ofRealCLM.hasFDerivAt (x := t)).const_add v).hasDerivAt
      rw [(H.hasFDerivAt.comp_hasDerivAt t hline).deriv,
        InnerProductSpace.toDual_apply_apply]
      exact (real_inner_le_norm _ _).trans (by simpa using hp')
    have hInt : (∫ t in a..b, deriv (F ∘ L) t) ≤ ∫ _ in a..b, (1 : ℝ) := by
      have H : ∀ᵐ t ∂(volume.restrict (Ioc a b)), deriv (F ∘ L) t ≤ 1 := by
        rw [ae_restrict_iff' measurableSet_Icc] at hder
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hder] with t ht ht'
        exact ht (Ioc_subset_Icc_self ht')
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact integral_mono_ae hac.intervalIntegrable_deriv.1 intervalIntegrable_const.1 H
    rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hInt
    change F (L b) - F (L a) ≤ b - a at hInt
    rw [← heq (Metric.ball_subset_closedBall (hinside v hvU b ⟨hab, le_rfl⟩)),
      ← heq (Metric.ball_subset_closedBall (hinside v hvU a ⟨le_rfl, hab⟩))] at hInt
    exact hInt
  by_contra! hbad
  let V := U ∩ {v : ℂ | b - a < f (v + (b : ℂ)) - f (v + (a : ℂ))}
  have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const
    ((hf.comp (continuous_id.add continuous_const)).sub (hf.comp (continuous_id.add continuous_const))))
  have h0 : (0 : ℂ) ∈ V := ⟨by simpa [U] using sub_pos.mpr hmR, by simpa using hbad⟩
  have hnull : volume V = 0 := by
    have h : ∀ᵐ v : ℂ, v ∉ V := by
      filter_upwards [hshift] with v hv
      exact fun h => (not_lt_of_ge (hv h.1)) h.2
    simpa using ae_iff.mp h
  exact (hV.measure_pos volume ⟨0, h0⟩).ne' hnull

end OMA461639

open OMA461639

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461639.main) := by
  intro H
  have hO : IsOpen disk := Metric.isOpen_ball
  have hC : IsSimplyConnected disk := by
    have : ContractibleSpace disk := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, center_mem⟩
    change SimplyConnectedSpace disk
    infer_instance
  obtain ⟨f, heq, hf, hl, hg⟩ := H disk disk data (gradient data) hO hC (convex_ball _ _)
    (fun z _ => (smooth_data.differentiable (by decide) z).hasFDerivAt.hasGradientAt)
    (fun _ _ => ⟨smooth_data.continuous.continuousWithinAt,
      ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp
        (smooth_data.continuous_fderiv (by decide))).continuousWithinAt⟩)
    ⟨walk, walk_smooth, by simpa using walk_image 0, ⟨0, center_mem, walk_turn⟩,
      trace_image, ⟨0, by rw [hO.interior_eq]; exact center_mem, trace_turn⟩⟩
  let S := {t : ℝ | f (t : ℂ) - f ((-t : ℝ) : ℂ) ≤ t - (-t)}
  have hS : IsClosed S := isClosed_le
    ((hf.comp Complex.continuous_ofReal).sub (hf.comp (Complex.continuous_ofReal.comp continuous_neg)))
    (continuous_id.sub continuous_neg)
  have hsub : Ioo (0 : ℝ) 1 ⊆ S := by
    intro t ht
    apply interior_bound f hf hl hg
    · simpa [abs_of_pos ht.1] using ht.2
    · simpa [abs_of_pos ht.1] using ht.2
    · linarith [ht.1]
  have hlim : (1 : ℝ) ∈ S := hS.closure_subset_iff.mpr hsub (by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp)
  have hp : (1 : ℂ) ∈ diskᶜ := by simp [disk]
  have hn : (-1 : ℂ) ∈ diskᶜ := by simp [disk]
  simp only [S, mem_ofPred_eq, Complex.ofReal_one, Complex.ofReal_neg] at hlim
  norm_num [heq hp, heq hn, data] at hlim
