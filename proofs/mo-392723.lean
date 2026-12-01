import OMAStatements.S_mo_392723

namespace OMA.Mo392723

open MeasureTheory Complex Set Filter
open scoped BigOperators
open OMA.S_mo_392723 (angle W)

local instance : IsProbabilityMeasure angle :=
  ⟨by simp [angle, Real.volume_Ioc]⟩

private noncomputable def wave (r t : ℝ) : ℂ := circleMap 0 r (2 * Real.pi * t)

private lemma wave_def (r t : ℝ) :
    wave r t = (r : ℂ) * exp (2 * Real.pi * t * I) := by
  simp [wave, circleMap_zero]

@[simp] private lemma norm_wave (r t : ℝ) : ‖wave r t‖ = |r| :=
  norm_circleMap_zero _ _

private lemma continuous_wave (r : ℝ) : Continuous (wave r) :=
  (continuous_circleMap _ _).comp (by fun_prop)

private lemma shifted_circle_ne_zero {r : ℝ} (hr : 0 < r) {c : ℂ}
    (hc : ‖c‖ ≠ r) (θ : ℝ) : c + circleMap 0 r θ ≠ 0 := by
  intro h
  have hz : circleMap 0 r θ = -c := eq_neg_of_add_eq_zero_right h
  have hn := congrArg norm hz
  rw [norm_circleMap_zero, abs_of_pos hr, norm_neg] at hn
  exact hc hn.symm

/-- The angular mean of the real part of `z / (c + z)` is the winding number of
    the translated circle, provided that it does not pass through zero. -/
private lemma angular_mean {r : ℝ} (hr : 0 < r) (c : ℂ) (hc : ‖c‖ ≠ r) :
    (∫ t, (wave r t / (c + wave r t)).re ∂angle) = if ‖c‖ < r then 1 else 0 := by
  let f : ℝ → ℂ := fun θ => circleMap 0 r θ / (c + circleMap 0 r θ)
  have hf : Continuous f :=
    (continuous_circleMap _ _).div (continuous_const.add (continuous_circleMap _ _))
      (shifted_circle_ne_zero hr hc)
  have hi : Integrable (fun t => wave r t / (c + wave r t)) angle := by
    change Integrable (fun t => f (2 * Real.pi * t)) angle
    exact ((hf.comp (by fun_prop)).intervalIntegrable 0 1).1
  have hcircle : (∮ z in C(0, r), (z - -c)⁻¹) =
      if ‖c‖ < r then (2 * Real.pi : ℂ) * I else 0 := by
    split_ifs with h
    · apply circleIntegral.integral_sub_inv_of_mem_ball
      simpa [Metric.mem_ball, dist_eq_norm] using h
    · have hlt : r < ‖c‖ := lt_of_le_of_ne (le_of_not_gt h) hc.symm
      apply DiffContOnCl.circleIntegral_eq_zero hr.le
      apply DifferentiableOn.diffContOnCl
      · intro z hz
        have hn : z - -c ≠ 0 := by
          intro he
          have he' : z = -c := sub_eq_zero.mp he
          have : ‖z‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.closure_ball_subset_closedBall hz
          rw [he', norm_neg] at this
          exact (not_le_of_gt hlt) this
        have hd : DifferentiableAt ℂ (fun w : ℂ => w - -c) z :=
          differentiableAt_id.sub_const _
        exact (hd.inv hn).differentiableWithinAt
  have hcalc : I * (∫ θ in 0..2 * Real.pi, f θ) =
      ∮ z in C(0, r), (z - -c)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [deriv_circleMap, smul_eq_mul, sub_neg_eq_add, f, div_eq_mul_inv]
    rw [add_comm c]
    ring
  have hscale : I * (2 * Real.pi : ℝ) * (∫ t, wave r t / (c + wave r t) ∂angle) =
      if ‖c‖ < r then I * (2 * Real.pi : ℝ) else 0 := by
    change I * (2 * Real.pi : ℝ) * (∫ t, f (2 * Real.pi * t) ∂angle) = _
    rw [angle, ← intervalIntegral.integral_of_le zero_le_one,
      mul_assoc I, ← Complex.real_smul,
      intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one, hcalc, hcircle]
    split_ifs <;> push_cast <;> ring
  have hcancel : (∫ t, wave r t / (c + wave r t) ∂angle) =
      if ‖c‖ < r then (1 : ℂ) else 0 := by
    apply mul_left_cancel₀ (a := I * (2 * Real.pi : ℝ))
    · exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr Real.two_pi_pos.ne')
    · rw [hscale]
      split_ifs <;> simp
  rw [show (fun t => (wave r t / (c + wave r t)).re) =
    (fun t => RCLike.re (wave r t / (c + wave r t))) from rfl, integral_re hi, hcancel]
  split_ifs <;> rfl

/-- The sign of the correction to one half depends only on the two radii. -/
private lemma angular_real_part (c z : ℂ) (h : c + z ≠ 0) :
    (z / (c + z)).re = 1 / 2 + (‖z‖ ^ 2 - ‖c‖ ^ 2) / (2 * ‖c + z‖ ^ 2) := by
  have hn : normSq (c + z) ≠ 0 := (normSq_eq_zero.not.mpr h)
  simp only [Complex.sq_norm, Complex.div_re]
  field_simp
  simp only [normSq_apply, add_re, add_im]
  ring

private lemma angular_integrable_bound {r : ℝ} (hr : 0 < r) (c : ℂ) :
    Integrable (fun t => (wave r t / (c + wave r t)).re) angle ∧
      (∫ t, ‖(wave r t / (c + wave r t)).re‖ ∂angle) ≤ 1 := by
  let f : ℝ → ℝ := fun t => (wave r t / (c + wave r t)).re
  have hm : Measurable f :=
    continuous_re.measurable.comp <| (continuous_wave r).measurable.div
      (continuous_const.add (continuous_wave r)).measurable
  change Integrable f angle ∧ (∫ t, ‖f t‖ ∂angle) ≤ 1
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) angle := integrable_const _
  by_cases hc : ‖c‖ = r
  · have hb : ∀ t, ‖f t‖ ≤ 1 := by
      intro t
      by_cases hz : c + wave r t = 0
      · simp [f, hz]
      · norm_num [f, angular_real_part c _ hz, hc, abs_of_pos hr]
    have hfi := hconst.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
    exact ⟨hfi, by simpa using integral_mono hfi.norm hconst hb⟩
  · have hz (t : ℝ) : c + wave r t ≠ 0 := shifted_circle_ne_zero hr hc _
    have hcont : Continuous f :=
      continuous_re.comp ((continuous_wave _).div (continuous_const.add (continuous_wave _)) hz)
    have hfi : Integrable f angle := (hcont.intervalIntegrable 0 1).1
    have hmean : (∫ t, f t ∂angle) = if ‖c‖ < r then 1 else 0 := angular_mean hr c hc
    refine ⟨hfi, ?_⟩
    by_cases hlt : ‖c‖ < r
    · have hpos (t : ℝ) : 0 ≤ f t := by
        unfold f
        rw [angular_real_part _ _ (hz t), norm_wave, abs_of_pos hr]
        exact add_nonneg (by norm_num) (div_nonneg (by nlinarith [norm_nonneg c]) (by positivity))
      simpa only [Real.norm_of_nonneg (hpos _), if_pos hlt] using hmean.le
    · have hb (t : ℝ) : ‖f t‖ ≤ 1 - f t := by
        rw [Real.norm_eq_abs, abs_le]
        refine ⟨by linarith, ?_⟩
        have ht : f t ≤ 1 / 2 := by
          unfold f
          rw [angular_real_part _ _ (hz t), norm_wave, abs_of_pos hr]
          have hle : r ≤ ‖c‖ := le_of_not_gt hlt
          have hn : r ^ 2 - ‖c‖ ^ 2 ≤ 0 := by nlinarith
          linarith [div_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 2 * ‖c + wave r t‖ ^ 2 by positivity)]
        linarith
      calc
        (∫ t, ‖f t‖ ∂angle) ≤ ∫ t, (1 - f t) ∂angle :=
          integral_mono hfi.norm (hconst.sub hfi) hb
        _ = 1 := by rw [integral_sub hconst hfi, hmean, if_neg hlt]; simp

private lemma ae_wave_notMem {r : ℝ} (hr : r ≠ 0) {s : Set ℂ} (hs : s.Countable) :
    ∀ᵐ t ∂angle, wave r t ∉ s := by
  have : NullSingletonClass angle := by unfold angle; infer_instance
  have hpre : (wave r ⁻¹' s).Countable :=
    (hs.preimage_circleMap 0 hr).preimage (mul_right_injective₀ Real.two_pi_pos.ne')
  exact hpre.ae_notMem angle

private lemma ae_shifted_wave_ne_zero {r : ℝ} (hr : r ≠ 0) (c : ℂ) :
    ∀ᵐ t ∂angle, c + wave r t ≠ 0 := by
  filter_upwards [ae_wave_notMem hr (countable_singleton (-c))] with t ht
  exact fun h => ht (mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_right h))

/-- With distinct centers, the two circle constraints allow at most two points. -/
private lemma ae_norm_shifted_wave_ne {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : c ≠ 0) (b : ℝ) :
    ∀ᵐ t ∂angle, ‖c + wave r t‖ ≠ b := by
  classical
  let s : Set ℂ := {z | dist z 0 = r ∧ dist z (-c) = b}
  have hs : s.Countable := by
    by_cases h : ∃ z ∈ s, ∃ w ∈ s, z ≠ w
    · obtain ⟨z, hz, w, hw, hzw⟩ := h
      refine ((Set.finite_singleton w).insert z).countable.mono ?_
      intro v hv
      have hc' : (0 : ℂ) ≠ -c := by simpa [eq_comm] using hc
      exact Set.mem_insert_iff.mpr
        (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
          Complex.finrank_real_complex hc' hzw hz.1 hw.1 hv.1 hz.2 hw.2 hv.2)
    · by_cases he : s.Nonempty
      · obtain ⟨z, hz⟩ := he
        refine (countable_singleton z).mono (fun w hw => ?_)
        exact mem_singleton_iff.mpr (not_ne_iff.mp (fun hne => h ⟨w, hw, z, hz, hne⟩))
      · rw [Set.not_nonempty_iff_eq_empty.mp he]
        exact countable_empty
  filter_upwards [ae_wave_notMem hr.ne' hs] with t ht
  intro he
  apply ht
  constructor
  · simp [dist_eq_norm, abs_of_pos hr]
  · simpa [dist_eq_norm, add_comm] using he

private noncomputable def angles (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => angle)

local instance (n : ℕ) : IsProbabilityMeasure (angles n) := by
  unfold angles
  infer_instance

private noncomputable def total {n : ℕ} (a : Fin n → ℝ) (t : Fin n → ℝ) : ℂ :=
  ∑ i, wave (a i) (t i)

private lemma continuous_total {n : ℕ} (a : Fin n → ℝ) : Continuous (total a) := by
  unfold total
  exact continuous_finsetSum _ fun i _ => (continuous_wave (a i)).comp (continuous_apply i)

private noncomputable def splitAngle {n : ℕ} (j : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.addLeft j).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

private lemma splitAngle_apply {n : ℕ} (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) :
    splitAngle j t = (t j, fun i => t (j + i.succ)) := by
  let g := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.addLeft j).symm t
  have he (i : Fin (n + 1)) : g i = t (j + i) := by
    dsimp only [g]
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
      (Equiv.addLeft j).symm t (j + i)
  change (g 0, fun i : Fin n => g i.succ) = (t j, fun i : Fin n => t (j + i.succ))
  exact Prod.ext (by simpa only [add_zero] using he 0) (funext fun i => he i.succ)

private lemma splitAngle_preserving {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (splitAngle j) (angles (n + 1)) (angle.prod (angles n)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => angle) 0).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => angle) (Equiv.addLeft j).symm)

private lemma total_decompose {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (t : Fin (n + 1) → ℝ) :
    total a t = total (fun i : Fin n => a (j + i.succ)) (splitAngle j t).2 + wave (a j) (t j) := by
  rw [splitAngle_apply]
  unfold total
  rw [← Equiv.sum_comp (Equiv.addLeft j) (fun i => wave (a i) (t i)), Fin.sum_univ_succ]
  simp [add_comm]

private lemma total_split {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (p : ℝ × (Fin n → ℝ)) :
    total a ((splitAngle j).symm p) = total (fun i : Fin n => a (j + i.succ)) p.2 + wave (a j) p.1 := by
  let t := (splitAngle j).symm p
  have h : splitAngle j t = p := (splitAngle j).apply_symm_apply p
  have hfirst : t j = p.1 := by
    simpa only [splitAngle_apply] using congrArg Prod.fst h
  rw [total_decompose a j t, h, hfirst]

private lemma ae_total_iff {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    {s : Set ℂ} (hs : MeasurableSet s) :
    (∀ᵐ t ∂angles (n + 1), total a t ∈ s) ↔
      ∀ᵐ v ∂angles n, ∀ᵐ u ∂angle,
        total (fun i : Fin n => a (j + i.succ)) v + wave (a j) u ∈ s := by
  have hm : MeasurableSet {p : ℝ × (Fin n → ℝ) | total a ((splitAngle j).symm p) ∈ s} :=
    hs.preimage ((continuous_total a).measurable.comp (splitAngle j).symm.measurable)
  rw [← ((splitAngle_preserving j).symm (splitAngle j)).map_eq,
    (splitAngle j).symm.measurableEmbedding.ae_map_iff, Measure.ae_prod_iff_ae_ae hm, Measure.ae_ae_comm hm]
  simp_rw [total_split]

private lemma ae_total_ne_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (h : a 0 ≠ 0) :
    ∀ᵐ t ∂angles (n + 1), total a t ≠ 0 := by
  exact (ae_total_iff a 0 (measurableSet_singleton (0 : ℂ)).compl).2
    (Eventually.of_forall fun v => ae_shifted_wave_ne_zero h (total (fun i => a (0 + i.succ)) v))

private lemma ae_norm_total_ne {n : ℕ} (a : Fin (n + 2) → ℝ) (ha : ∀ i, 0 < a i) (b : ℝ) :
    ∀ᵐ t ∂angles (n + 2), ‖total a t‖ ≠ b := by
  have hs : MeasurableSet {z : ℂ | ‖z‖ ≠ b} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  refine (ae_total_iff a 0 hs).2 ?_
  filter_upwards [ae_total_ne_zero (n := n) (fun i => a (0 + i.succ)) (ha _).ne'] with v hv
  exact ae_norm_shifted_wave_ne (ha 0) hv b

private noncomputable def kernel {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (t : Fin n → ℝ) : ℝ :=
  (wave (a j) (t j) / total a t).re

/-- The angular mean of one summand gives the probability that its radius is larger
    than the norm of the sum of the remaining vectors. -/
private lemma integral_kernel {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (ha : 0 < a j)
    (htie : ∀ᵐ v ∂angles n, ‖total (fun i : Fin n => a (j + i.succ)) v‖ ≠ a j) :
    Integrable (kernel a j) (angles (n + 1)) ∧
      (∫ t, kernel a j t ∂angles (n + 1)) = W (a j) (fun i : Fin n => a (j + i.succ)) := by
  let b : Fin n → ℝ := fun i => a (j + i.succ)
  let f : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    (wave (a j) p.1 / (total b p.2 + wave (a j) p.1)).re
  have hw : Continuous (fun p : ℝ × (Fin n → ℝ) => wave (a j) p.1) :=
    (continuous_wave (a j)).comp continuous_fst
  have ht : Continuous (fun p : ℝ × (Fin n → ℝ) => total b p.2) :=
    (continuous_total b).comp continuous_snd
  have hf : Measurable f :=
    continuous_re.measurable.comp (hw.measurable.div (ht.add hw).measurable)
  have hbound (v : Fin n → ℝ) := angular_integrable_bound ha (total b v)
  have hfi : Integrable f (angle.prod (angles n)) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).2 ⟨Eventually.of_forall fun v => (hbound v).1, ?_⟩
    refine (integrable_const (1 : ℝ)).mono' hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
    exact Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (hbound v).2
  have hcomp : kernel a j ∘ (splitAngle j).symm = f := by
    funext p
    have hfirst : ((splitAngle j).symm p) j = p.1 := by
      simpa only [splitAngle_apply] using congrArg Prod.fst ((splitAngle j).apply_symm_apply p)
    simp only [Function.comp_apply, kernel, total_split, hfirst, f, b]
  have hpres := (splitAngle_preserving j).symm (splitAngle j)
  constructor
  · rw [← hpres.integrable_comp_emb (splitAngle j).symm.measurableEmbedding, hcomp]
    exact hfi
  · rw [← hpres.integral_comp' (kernel a j), show (fun p => kernel a j ((splitAngle j).symm p)) = f from hcomp,
      integral_prod_symm f hfi]
    let s : Set (Fin n → ℝ) := {v | ‖total b v‖ < a j}
    have hs : MeasurableSet s := measurableSet_lt ((continuous_total b).norm.measurable) measurable_const
    calc
      (∫ v, ∫ u, f (u, v) ∂angle ∂angles n) = ∫ v, s.indicator (fun _ => (1 : ℝ)) v ∂angles n := by
        apply integral_congr_ae
        filter_upwards [htie] with v hv
        rw [show (∫ u, f (u, v) ∂angle) = if ‖total b v‖ < a j then 1 else 0 from
          angular_mean ha (total b v) hv]
        classical
        simp only [Set.indicator_apply, s, Set.mem_ofPred_eq]
      _ = W (a j) b := by
        rw [integral_indicator_const (1 : ℝ) hs]
        simp only [smul_eq_mul, mul_one, Measure.real, s, angles, W, total, wave_def]

private lemma sum_W_eq_one {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (htie : ∀ j : Fin (n + 1), ∀ᵐ v ∂angles n, ‖total (fun i : Fin n => a (j + i.succ)) v‖ ≠ a j) :
    ∑ j : Fin (n + 1), W (a j) (fun i : Fin n => a (j + i.succ)) = 1 := by
  have hk (j : Fin (n + 1)) := integral_kernel a j (ha j) (htie j)
  calc
    _ = ∑ j : Fin (n + 1), ∫ t, kernel a j t ∂angles (n + 1) :=
      Finset.sum_congr rfl fun j _ => (hk j).2.symm
    _ = ∫ t, (∑ j : Fin (n + 1), kernel a j t) ∂angles (n + 1) :=
      (integral_finsetSum _ (fun j _ => (hk j).1)).symm
    _ = 1 := by
      have hs : (fun t => ∑ j : Fin (n + 1), kernel a j t) =ᵐ[angles (n + 1)] (fun _ => 1) := by
        filter_upwards [ae_total_ne_zero a (ha 0).ne'] with t ht
        change (∑ j : Fin (n + 1), reCLM (wave (a j) (t j) / total a t)) = 1
        rw [← map_sum reCLM, ← Finset.sum_div]
        change (total a t / total a t).re = 1
        rw [div_self ht, one_re]
      rw [integral_congr_ae hs]
      simp

private lemma norm_total_one (a : Fin 1 → ℝ) (ha : 0 < a 0) (t : Fin 1 → ℝ) :
    ‖total a t‖ = a 0 := by
  simp [total, abs_of_pos ha]

private lemma W_one_eq_zero (r : ℝ) (a : Fin 1 → ℝ) (ha : 0 < a 0) (h : a 0 = r) :
    W r a = 0 := by
  have he : {t : Fin 1 → ℝ | ‖total a t‖ < r} = ∅ := by
    ext t
    simp [norm_total_one a ha t, h]
  simp only [W, ← wave_def]
  change ((angles 1) {t | ‖total a t‖ < r}).toReal = 0
  rw [he, measure_empty, ENNReal.toReal_zero]

private lemma sum_W_one_equal (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i) (he : a 0 = a 1) :
    ∑ j : Fin 2, W (a j) (fun i : Fin 1 => a (j + i.succ)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply W_one_eq_zero _ _ (ha _)
  fin_cases j
  · change a 1 = a 0
    exact he.symm
  · change a 0 = a 1
    exact he

private lemma ae_no_ties (n : ℕ) (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (he : ¬ (n = 1 ∧ a 0 = a 1)) (j : Fin (n + 1)) :
    ∀ᵐ v ∂angles n, ‖total (fun i : Fin n => a (j + i.succ)) v‖ ≠ a j := by
  cases n with
  | zero =>
    exact Eventually.of_forall fun v => by simpa [total] using (ha j).ne
  | succ n =>
    cases n with
    | zero =>
      have hn : a 0 ≠ a 1 := fun h => he ⟨rfl, h⟩
      refine Eventually.of_forall fun v => ?_
      rw [norm_total_one _ (ha _) v]
      fin_cases j
      · change a 1 ≠ a 0
        exact hn.symm
      · change a 0 ≠ a 1
        exact hn
    | succ n =>
      exact ae_norm_total_ne (fun i => a (j + i.succ)) (fun i => ha _) (a j)

end OMA.Mo392723

open OMA.Mo392723 in
theorem OMA.solution : type_of% @OMA.S_mo_392723.main := by
  intro n a ha
  by_cases he : n = 1 ∧ a 0 = a 1
  · rcases he with ⟨rfl, he⟩
    rw [sum_W_one_equal a ha he]
    simp [he]
  · exact iff_of_true (sum_W_eq_one a ha (ae_no_ties n a ha he)) he
