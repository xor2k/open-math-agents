import OMAStatements.S_mo_462635
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

noncomputable section

namespace OMA_Helpers

open OMA.S_mo_462635

private def zeroStroke : Stroke := ⟨0, by norm_num⟩

private theorem min_stroke {f : Stroke → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    ∃ t, f t = ⨅ s, f s := by
  let : CompactSpace Stroke := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨t, -, ht⟩ := LowerSemicontinuousOn.exists_isMinOn
    (show (Set.univ : Set Stroke).Nonempty from ⟨zeroStroke, Set.mem_univ _⟩)
    isCompact_univ (hf.lowerSemicontinuousOn Set.univ)
  exact ⟨t, le_antisymm (le_iInf fun s => ht (Set.mem_univ s)) (iInf_le _ t)⟩

private theorem next_cont (c : ℝ) (z : ℝ) :
    Continuous (fun p : ℝ × Stroke => nextRadius c p.1 p.2 z) := by
  unfold nextRadius
  fun_prop

private theorem next_cont_z (c r : ℝ) (t : Stroke) : Continuous (nextRadius c r t) := by
  unfold nextRadius
  fun_prop

private theorem cost_lsc (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun p : ℝ × Stroke => cost c f p.1 p.2) := by
  intro p
  apply lowerSemicontinuousAt_iff_le_liminf.mpr
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_liminf_le fun q => ?_)
  · exact lowerSemicontinuousAt_iff_le_liminf.mp (hf.comp (next_cont c z) p)
  · exact hf.measurable.comp (next_cont_z c q.1 q.2).measurable

private theorem inf_cost_lsc (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun r => ⨅ t, cost c f r t) := by
  let : CompactSpace Stroke := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have he : (fun r => ⨅ t, cost c f r t) ⁻¹' Iic a =
      Prod.fst '' ((fun p : ℝ × Stroke => cost c f p.1 p.2) ⁻¹' Iic a) := by
    ext r
    constructor
    · intro hr
      obtain ⟨t, ht⟩ := min_stroke ((cost_lsc c hf).comp
        (continuous_const.prodMk continuous_id : Continuous (fun t : Stroke => (r,t))))
      exact ⟨(r,t), ht.trans_le hr, rfl⟩
    · rintro ⟨⟨r',t⟩, ht, rfl⟩
      exact (iInf_le (cost c f r') t).trans (show cost c f r' t ≤ a from ht)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ ((lowerSemicontinuous_iff_isClosed_preimage.mp
    (cost_lsc c hf)) a)

private theorem horizon_lsc (c : ℝ) (n : ℕ) : LowerSemicontinuous (horizon c n) := by
  induction n with
  | zero => exact lowerSemicontinuous_const
  | succ n ih =>
    intro r a ha
    change a < compactStep c (horizon c n) r at ha
    by_cases hr : 1 < r
    · simp only [compactStep, if_pos hr] at ha
      have hh := inf_cost_lsc c ih
      have ht : ∀ᶠ s in 𝓝 r, 1 < s := Ioi_mem_nhds hr
      have he : ∀ᶠ s in 𝓝 r, a < 1 + ⨅ t, cost c (horizon c n) s t := by
        by_cases ha' : a < 1
        · exact Eventually.of_forall fun s => ha'.trans_le le_self_add
        · have ha₁ : 1 ≤ a := le_of_not_gt ha'
          have hlt : a - 1 < ⨅ t, cost c (horizon c n) r t := by
            exact ENNReal.sub_lt_of_lt_add ha₁ (by simpa [add_comm] using ha)
          filter_upwards [hh r (a-1) hlt] with s hs
          exact (ENNReal.add_lt_add_left (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hs).trans_eq'
            (by rw [add_comm, tsub_add_cancel_of_le ha₁])
      filter_upwards [ht, he] with s hs he'
      simpa only [horizon, compactStep, if_pos hs] using he'
    · simp only [compactStep, if_neg hr] at ha
      exact Eventually.of_forall fun s => ha.trans_le bot_le

private theorem cost_mono (c : ℝ) {f g : ℝ → ℝ≥0∞} (h : f ≤ g) (r : ℝ) (t : Stroke) :
    cost c f r t ≤ cost c g r t := lintegral_mono fun z => h (nextRadius c r t z)

private theorem horizon_time (c : ℝ) : Monotone (horizon c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => bot_le
  | succ n ih =>
    intro r
    simp only [horizon, compactStep]
    split_ifs
    · exact add_le_add_right (iInf_mono fun t => cost_mono c ih r t) _
    · rfl

private theorem horizon_radius (c : ℝ) (n : ℕ) : Monotone (horizon c n) := by
  induction n with
  | zero => exact monotone_const
  | succ n ih =>
    intro x y hxy
    by_cases hx : 1 < x
    · simp only [horizon, compactStep, if_pos hx, if_pos (hx.trans_le hxy)]
      exact add_le_add_right (iInf_mono fun t => lintegral_mono fun z =>
        ih (mul_le_mul_of_nonneg_right hxy (abs_nonneg _))) _
    · simp [horizon, compactStep, hx]

private theorem radial_mono (c : ℝ) : Monotone (radialValue c) :=
  fun _ _ h => iSup_mono fun n => horizon_radius c n h

private theorem radial_inside (c r : ℝ) (hr : ¬ 1 < r) : radialValue c r = 0 := by
  apply le_antisymm (iSup_le fun n => ?_) bot_le
  cases n <;> simp [horizon, compactStep, hr]

private theorem cost_radial (c r : ℝ) (t : Stroke) :
    cost c (radialValue c) r t = ⨆ n, cost c (horizon c n) r t := by
  unfold cost radialValue
  exact lintegral_iSup (fun n => (horizon_lsc c n).measurable.comp (next_cont_z c r t).measurable)
    (fun _ _ h z => horizon_time c h (nextRadius c r t z))

private theorem compact_limit (c r : ℝ) (hr : 1 < r) :
    ∃ t, radialValue c r = 1 + cost c (radialValue c) r t ∧
      ∀ s, cost c (radialValue c) r t ≤ cost c (radialValue c) r s := by
  let F := fun n t => cost c (horizon c n) r t
  let a := ⨆ n, ⨅ t, F n t
  let S := fun n => {t | F n t ≤ a}
  have hl (n : ℕ) : LowerSemicontinuous (F n) :=
    (cost_lsc c (horizon_lsc c n)).comp (continuous_const.prodMk continuous_id)
  have hc (n : ℕ) : IsClosed (S n) := lowerSemicontinuous_iff_isClosed_preimage.mp (hl n) a
  have hne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨t, ht⟩ := min_stroke (hl n)
    exact ⟨t, ht.trans_le (le_iSup (fun n => ⨅ t, F n t) n)⟩
  let : CompactSpace Stroke := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun i _ hs => (cost_mono c (horizon_time c (Nat.le_succ i)) r _).trans hs)
    hne ((hc 0).isCompact) hc
  have hu : cost c (radialValue c) r t ≤ a := by
    rw [cost_radial]
    exact iSup_le (mem_iInter.mp ht)
  have ha (s : Stroke) : a ≤ cost c (radialValue c) r s := by
    rw [cost_radial]
    exact iSup_mono fun n => iInf_le (F n) s
  refine ⟨t, ?_, fun s => hu.trans (ha s)⟩
  rw [le_antisymm hu (ha t), ENNReal.add_iSup]
  apply le_antisymm
  · apply iSup_le
    intro n
    cases n with
    | zero => exact bot_le
    | succ n => exact le_iSup_of_le n (by simp [F, horizon, compactStep, hr])
  · apply iSup_le
    intro n
    exact le_iSup_of_le (n+1) (by simp [F, horizon, compactStep, hr])

private instance : IsProbabilityMeasure normal := by
  unfold normal
  infer_instance

private theorem affine_square (a b : ℝ) :
    (∫⁻ z, ENNReal.ofReal ((a + b*z)^2) ∂normal) = ENNReal.ofReal (a^2+b^2) := by
  have hLp : MemLp (fun z : ℝ => z) 2 normal := by
    exact memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hz : Integrable (fun z : ℝ => z) normal := hLp.integrable (by norm_num)
  have hz2 : Integrable (fun z : ℝ => z^2) normal := hLp.integrable_sq
  have hm : (∫ z, z ∂normal) = 0 := integral_id_gaussianReal
  have hv : (∫ z, z^2 ∂normal) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa [normal, id, integral_id_gaussianReal] using h
  have hl : Integrable (fun z => a^2 + (2*a*b)*z + b^2 * z^2) normal :=
    ((integrable_const _).add (hz.const_mul _)).add (hz2.const_mul _)
  have he : (fun z => (a + b*z)^2) = (fun z => a^2 + (2*a*b)*z + b^2*z^2) := by
    funext z
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (he.symm ▸ hl)
    (Eventually.of_forall fun z => sq_nonneg (a + b*z)), he]
  congr 1
  calc
    _ = (∫ z, a^2 + (2*a*b)*z ∂normal) + ∫ z, b^2 * z^2 ∂normal :=
      integral_add (integrable_const (a^2) |>.add (hz.const_mul (2*a*b))) (hz2.const_mul (b^2))
    _ = ((∫ _ : ℝ, a^2 ∂normal) + ∫ z, (2*a*b)*z ∂normal) + ∫ z, b^2 * z^2 ∂normal := by
      rw [integral_add (integrable_const (a^2)) (hz.const_mul (2*a*b))]
    _ = _ := by
      rw [show (∫ z, (2*a*b)*z ∂normal) = (2*a*b)*(∫ z, z ∂normal) from
        integral_const_mul (2*a*b) (fun z : ℝ => z)]
      simp [integral_const_mul, hm, hv]

private def fixedStroke (c : ℝ) (hc : 0 < c) : Stroke :=
  ⟨1/(1+c), div_nonneg zero_le_one (by linarith),
    (div_le_iff₀ (by linarith : 0 < 1+c)).2 (by linarith)⟩

private def rate (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c/(1+c))

private theorem fixed_square (c : ℝ) (hc : 0 < c) (r : ℝ) :
    ∫⁻ z, ENNReal.ofReal (nextRadius c r (fixedStroke c hc) z ^ 2) ∂normal =
      ENNReal.ofReal (r^2) * rate c := by
  have hs : (Real.sqrt c)^2 = c := Real.sq_sqrt hc.le
  have hden : 1 + c ≠ 0 := by linarith
  let t : ℝ := (fixedStroke c hc : Stroke)
  have he (z : ℝ) : nextRadius c r (fixedStroke c hc) z ^ 2 =
      (r*(1-t) + r*t*Real.sqrt c*z)^2 := by
    change (r * |1-t+t*Real.sqrt c*z|)^2 = _
    rw [mul_pow, sq_abs]
    ring
  simp_rw [he, affine_square, rate, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  dsimp [t, fixedStroke]
  field_simp
  linear_combination r^2 * hs

private theorem horizon_bound (c : ℝ) (hc : 0 < c) (n : ℕ) (r : ℝ) :
    horizon c n r ≤ ∑ k ∈ Finset.range n, min 1 (ENNReal.ofReal (r^2) * rate c ^ k) := by
  induction n generalizing r with
  | zero => simp [horizon]
  | succ n ih =>
    by_cases hr : 1 < r
    · simp only [horizon, compactStep, if_pos hr, Finset.sum_range_succ']
      have hfirst : min 1 (ENNReal.ofReal (r^2) * rate c ^ 0) = 1 := by
        simp only [pow_zero, mul_one]
        exact min_eq_left (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by nlinarith))
      rw [hfirst, add_comm _ (1 : ℝ≥0∞)]
      refine add_le_add_right ((iInf_le _ (fixedStroke c hc)).trans ?_) 1
      unfold cost
      refine (lintegral_mono fun z => ih (nextRadius c r (fixedStroke c hc) z)).trans ?_
      rw [lintegral_finsetSum _ (fun k _ => by
        exact measurable_const.min
          ((ENNReal.measurable_ofReal.comp
            ((next_cont_z c r (fixedStroke c hc)).pow 2).measurable).mul_const _))]
      apply Finset.sum_le_sum
      intro k _
      apply le_min
      · exact (lintegral_mono fun _ => min_le_left _ _).trans_eq (by simp)
      · refine (lintegral_mono fun _ => min_le_right _ _).trans ?_
        have hm : Measurable (fun z => ENNReal.ofReal (nextRadius c r (fixedStroke c hc) z ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((next_cont_z c r (fixedStroke c hc)).pow 2).measurable
        rw [lintegral_mul_const _ hm, fixed_square c hc, pow_succ' (rate c) k, mul_assoc]
    · simp [horizon, compactStep, hr]

private theorem radial_bound (c : ℝ) (hc : 0 < c) (r : ℝ) :
    radialValue c r ≤ explicitBound c r ∧ explicitBound c r < ∞ := by
  constructor
  · exact iSup_le fun n => (horizon_bound c hc n r).trans (ENNReal.sum_le_tsum _)
  · unfold explicitBound
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => min_le_right _ _) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.mul_lt_top_iff]
    left
    refine ⟨ENNReal.ofReal_lt_top, tsum_geometric_lt_top.mpr ?_⟩
    rw [ENNReal.ofReal_lt_one]
    exact (div_lt_iff₀ (by linarith : 0 < 1+c)).2 (by linarith)

private theorem radial_lsc (c : ℝ) : LowerSemicontinuous (radialValue c) := by
  intro r a h
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp h
  filter_upwards [horizon_lsc c n r a hn] with s hs
  exact hs.trans_le (le_iSup (fun n => horizon c n s) n)

private theorem normal_neg : MeasurePreserving (fun z : ℝ => -z) normal normal := by
  refine ⟨by fun_prop, ?_⟩
  have h : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  simpa [normal, Pi.neg_def] using (gaussianReal_neg h).map_eq

private def intervalProb (d a : ℝ) : ℝ≥0∞ :=
  normal (Icc (-d-a) (d-a))

private theorem interval_antitone (d : ℝ) (hd : 0 ≤ d) :
    AntitoneOn (intervalProb d) (Ici 0) := by
  let p := gaussianPDFReal 0 1
  have hp : Continuous p := by
    dsimp only [p, gaussianPDFReal_def]
    fun_prop
  let P := fun u => ∫ z in 0..u, p z
  have hP (u : ℝ) : HasDerivAt P (p u) u :=
    intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 u)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  let F := fun a => P (d-a) - P (-d-a)
  have hF (a : ℝ) : HasDerivAt F (p (-d-a) - p (d-a)) a := by
    have hu := (hP (d-a)).comp a ((hasDerivAt_const a d).sub (hasDerivAt_id a))
    have hl := (hP (-d-a)).comp a ((hasDerivAt_const a (-d)).sub (hasDerivAt_id a))
    convert hu.sub hl using 1 <;> first | rfl | ring
  have hm : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun a _ => (hF a).continuousAt.continuousWithinAt)
      (fun a _ => (hF a).differentiableAt.differentiableWithinAt) ?_
    intro a ha
    have ha' : 0 ≤ a := interior_subset ha
    rw [(hF a).deriv, sub_nonpos]
    unfold p
    rw [gaussianPDFReal_def]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith [mul_nonneg hd ha']
  have he (a : ℝ) : intervalProb d a = ENNReal.ofReal (F a) := by
    unfold intervalProb normal
    rw [gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0),
      integral_Icc_eq_integral_Ioc (μ := volume) (f := gaussianPDFReal 0 1),
      ← intervalIntegral.integral_of_le (μ := volume) (by linarith : -d-a ≤ d-a)]
    congr 1
    have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hp.intervalIntegrable 0 (-d-a)) (hp.intervalIntegrable (-d-a) (d-a))
    change (∫ z in -d-a..d-a, p z) = P (d-a) - P (-d-a)
    change P (-d-a) + (∫ z in -d-a..d-a, p z) = P (d-a) at hi
    linarith
  intro a ha b hb hab
  rw [he a, he b]
  exact ENNReal.ofReal_le_ofReal (hm ha hb hab)

private theorem interval_even (d a : ℝ) : intervalProb d (-a) = intervalProb d a := by
  have hm := Measure.map_apply (μ := normal) normal_neg.measurable
    (measurableSet_Icc (a := -d-a) (b := d-a))
  rw [normal_neg.map_eq] at hm
  unfold intervalProb
  rw [hm]
  congr 1
  ext z
  change (-d - -a ≤ z ∧ z ≤ d - -a) ↔ (-d-a ≤ -z ∧ -z ≤ d-a)
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private def affineProb (a b k : ℝ) : ℝ≥0∞ :=
  normal {z | |a+b*z| ≤ k}

private theorem affineProb_neg (a b k : ℝ) :
    affineProb a (-b) k = affineProb a b k := by
  have hs : MeasurableSet {z : ℝ | |a+b*z| ≤ k} := by
    exact measurableSet_le (by fun_prop) measurable_const
  have hm := Measure.map_apply (μ := normal) normal_neg.measurable hs
  rw [normal_neg.map_eq] at hm
  symm
  refine hm.trans ?_
  congr 1
  ext z
  change |a+b*(-z)| ≤ k ↔ |a+(-b)*z| ≤ k
  rw [mul_neg, neg_mul]

private theorem affineProb_pos (a b k : ℝ) (hb : 0 < b) :
    affineProb a b k = intervalProb (k/b) (a/b) := by
  unfold affineProb intervalProb
  congr 1
  ext z
  change |a+b*z| ≤ k ↔ -(k/b)-a/b ≤ z ∧ z ≤ k/b-a/b
  rw [abs_le, ← neg_div, ← sub_div, ← sub_div, div_le_iff₀ hb, le_div_iff₀ hb]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem affineProb_shift (a A b k : ℝ) (h : |a| ≤ |A|) (hb : b ≠ 0) :
    affineProb A b k ≤ affineProb a b k := by
  by_cases hk : 0 ≤ k
  · have hb' : 0 < |b| := abs_pos.mpr hb
    have hsign (m : ℝ) : affineProb m b k = affineProb m |b| k := by
      by_cases h₀ : 0 ≤ b
      · rw [abs_of_nonneg h₀]
      · rw [abs_of_neg (lt_of_not_ge h₀), affineProb_neg]
    have hmean (m : ℝ) : intervalProb (k/|b|) (m/|b|) =
        intervalProb (k/|b|) (|m|/|b|) := by
      by_cases h₀ : 0 ≤ m
      · rw [abs_of_nonneg h₀]
      · rw [abs_of_neg (lt_of_not_ge h₀), neg_div, interval_even]
    rw [hsign A, hsign a, affineProb_pos _ _ _ hb', affineProb_pos _ _ _ hb', hmean A, hmean a]
    exact interval_antitone _ (div_nonneg hk hb'.le)
      (div_nonneg (abs_nonneg _) hb'.le) (div_nonneg (abs_nonneg _) hb'.le)
      (div_le_div_of_nonneg_right h hb'.le)
  · have he (m : ℝ) : {z : ℝ | |m+b*z| ≤ k} = ∅ := by
      ext z
      change (|m+b*z| ≤ k) ↔ False
      rw [iff_false]
      exact fun h => hk ((abs_nonneg _).trans h)
    simp [affineProb, he]

private theorem centered_scale (b B k : ℝ) (h : |b| ≤ |B|) :
    affineProb 0 B k ≤ affineProb 0 b k := by
  apply measure_mono
  intro z hz
  change |0+b*z| ≤ k
  change |0+B*z| ≤ k at hz
  simpa only [zero_add, abs_mul] using
    (mul_le_mul_of_nonneg_right h (abs_nonneg z)).trans (by simpa only [zero_add, abs_mul] using hz)

private theorem lower_set_probability {X Y : ℝ → ℝ} (hX : Continuous X) (hY : Continuous Y)
    (h : ∀ k, normal {z | Y z ≤ k} ≤ normal {z | X z ≤ k})
    {f : ℝ → ℝ≥0∞} (hf : Monotone f) (hl : LowerSemicontinuous f) (ht : ∀ y, f y ≠ ∞) :
    (∫⁻ z, f (X z) ∂normal) ≤ ∫⁻ z, f (Y z) ∂normal := by
  let g := fun x => (f x).toReal
  have he (x : ℝ) : ENNReal.ofReal (g x) = f x := ENNReal.ofReal_toReal (ht x)
  have hg : Measurable g := hl.measurable.ennreal_toReal
  simp_rw [← he]
  rw [lintegral_eq_lintegral_meas_lt normal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (hg.comp hX.measurable).aemeasurable,
    lintegral_eq_lintegral_meas_lt normal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (hg.comp hY.measurable).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with a ha
  have ha₀ : 0 ≤ a := le_of_lt (show 0 < a from ha)
  have hlt (x : ℝ) : a < g x ↔ ENNReal.ofReal a < f x :=
    (ENNReal.ofReal_lt_iff_lt_toReal ha₀ (ht x)).symm
  let S := f ⁻¹' Iic (ENNReal.ofReal a)
  have hS (Z : ℝ → ℝ) : {z | a < g (Z z)} = (Z ⁻¹' S)ᶜ := by
    ext z
    exact (hlt (Z z)).trans not_le.symm
  rw [hS X, hS Y]
  by_cases hempty : S = ∅
  · simp [hempty]
  by_cases hfull : S = univ
  · simp [hfull]
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    simpa [Set.eq_univ_iff_forall] using hfull
  have hb : BddAbove S := ⟨y, fun x hx => le_of_not_gt fun hyx => hy ((hf hyx.le).trans hx)⟩
  have hc : IsClosed S := lowerSemicontinuous_iff_isClosed_preimage.mp hl _
  have hs : S = Iic (sSup S) := by
    ext x
    exact ⟨fun hx => le_csSup hb hx, fun hx => (hf hx).trans (hc.csSup_mem hne hb)⟩
  rw [hs, measure_compl (hX.measurable measurableSet_Iic) (measure_ne_top _ _),
    measure_compl (hY.measurable measurableSet_Iic) (measure_ne_top _ _)]
  exact tsub_le_tsub_left (h (sSup S)) _

private theorem affine_cost_le {f : ℝ → ℝ≥0∞} (hf : Monotone f)
    (hl : LowerSemicontinuous f) (ht : ∀ y, f y ≠ ∞) {a b A B : ℝ}
    (h : ∀ k, affineProb A B k ≤ affineProb a b k) :
    (∫⁻ z, f |a+b*z| ∂normal) ≤ ∫⁻ z, f |A+B*z| ∂normal :=
  lower_set_probability (by fun_prop) (by fun_prop) h hf hl ht

private theorem compact_stroke (c r : ℝ) (hr : 0 ≤ r) (t : Stroke)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    cost c f r t = strokeCost c (fun y => f |y|) r (-(r*(t:ℝ))) := by
  unfold cost strokeCost
  rw [← normal_neg.lintegral_comp (f := fun z => f |r + -(r*(t:ℝ)) + -(r*(t:ℝ))*Real.sqrt c*z|)
    (hf.comp (by fun_prop))]
  apply lintegral_congr
  intro z
  congr 1
  unfold nextRadius
  calc
    _ = |r * (1-(t:ℝ)+(t:ℝ)*Real.sqrt c*z)| := by
      rw [abs_mul, abs_of_nonneg hr]
    _ = _ := by
      congr 1
      ring

private theorem stroke_sign (c x μ : ℝ) (f : ℝ → ℝ≥0∞) :
    strokeCost c (fun y => f |y|) (-x) (-μ) = strokeCost c (fun y => f |y|) x μ := by
  apply lintegral_congr
  intro z
  have h : -x + -μ + -μ * Real.sqrt c*z = -(x+μ+μ*Real.sqrt c*z) := by ring
  simp only [h, abs_neg]

private theorem restrict_pos (c : ℝ) (hc : 0 < c) (r μ : ℝ) (hr : 0 < r)
    {f : ℝ → ℝ≥0∞} (hf : Monotone f) (hl : LowerSemicontinuous f) (ht : ∀ y, f y ≠ ∞) :
    ∃ t, cost c f r t ≤ strokeCost c (fun y => f |y|) r μ := by
  by_cases hμ : |μ| ≤ r
  · let t : Stroke := ⟨|μ|/r, div_nonneg (abs_nonneg _) hr.le,
      (div_le_iff₀ hr).2 (by simpa using hμ)⟩
    refine ⟨t, ?_⟩
    rw [compact_stroke c r hr.le t hl.measurable]
    have hrt : r*(t:ℝ) = |μ| := by
      change r*(|μ|/r) = |μ|
      field_simp
    rw [hrt]
    by_cases h₀ : μ ≤ 0
    · simp [abs_of_nonpos h₀]
    · have hpos := lt_of_not_ge h₀
      unfold strokeCost
      apply affine_cost_le hf hl ht
      intro k
      simp only [abs_of_pos hpos, neg_mul, affineProb_neg]
      apply affineProb_shift
      · rw [abs_of_nonneg (by simpa [abs_of_pos hpos] using sub_nonneg.mpr hμ :
            0 ≤ r + -μ), abs_of_nonneg (by positivity : 0 ≤ r+μ)]
        linarith
      · exact mul_ne_zero hpos.ne' (Real.sqrt_pos.2 hc).ne'
  · let t : Stroke := ⟨1, by norm_num⟩
    refine ⟨t, ?_⟩
    rw [compact_stroke c r hr.le t hl.measurable]
    have he : r * (t : ℝ) = r := mul_one r
    rw [he]
    simp only [strokeCost, add_neg_cancel]
    apply affine_cost_le hf hl ht
    intro k
    have hm : r < |μ| := lt_of_not_ge hμ
    have hμ₀ : μ ≠ 0 := by
      intro e
      simp [e, not_lt_of_ge hr.le] at hm
    refine (affineProb_shift 0 (r+μ) (μ*Real.sqrt c) k (by simp)
      (mul_ne_zero hμ₀ (Real.sqrt_pos.2 hc).ne')).trans ?_
    apply centered_scale
    simp only [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg c), abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hm.le (Real.sqrt_nonneg c)

private theorem restrict_signed (c : ℝ) (hc : 0 < c) (x μ : ℝ) (hx : 0 < |x|)
    {f : ℝ → ℝ≥0∞} (hf : Monotone f) (hl : LowerSemicontinuous f) (ht : ∀ y, f y ≠ ∞) :
    ∃ t, cost c f |x| t ≤ strokeCost c (fun y => f |y|) x μ := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx ⊢
    exact restrict_pos c hc x μ hx hf hl ht
  · rw [abs_of_neg (lt_of_not_ge h)] at hx ⊢
    simpa [stroke_sign] using restrict_pos c hc (-x) (-μ) hx hf hl ht

private theorem optimal (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 1 < |x|) :
    ∃ μ, value c x = 1 + strokeCost c (value c) x μ ∧
      ∀ ν, strokeCost c (value c) x μ ≤ strokeCost c (value c) x ν := by
  obtain ⟨t, ht, hm⟩ := compact_limit c |x| hx
  have hmin (ν : ℝ) : cost c (radialValue c) |x| t ≤ strokeCost c (value c) x ν := by
    obtain ⟨s, hs⟩ := restrict_signed c hc x ν (by linarith)
      (radial_mono c) (radial_lsc c) (fun r => ((radial_bound c hc r).1.trans_lt
        (radial_bound c hc r).2).ne)
    exact (hm s).trans hs
  let μ := -(|x| * (t:ℝ))
  have he : cost c (radialValue c) |x| t = strokeCost c (value c) |x| μ :=
    compact_stroke c |x| (abs_nonneg _) t (radial_lsc c).measurable
  have hex : ∃ ν, cost c (radialValue c) |x| t = strokeCost c (value c) x ν := by
    by_cases h : 0 ≤ x
    · exact ⟨μ, he.trans (congrArg (fun y => strokeCost c (value c) y μ) (abs_of_nonneg h))⟩
    · refine ⟨-μ, he.trans ?_⟩
      have hs := (stroke_sign c |x| μ (radialValue c)).symm
      rwa [show -|x| = x by rw [abs_of_neg (lt_of_not_ge h), neg_neg]] at hs
  obtain ⟨ν, hν⟩ := hex
  exact ⟨ν, ht.trans (congrArg (fun u => 1+u) hν), fun w => hν.symm.trans_le (hmin w)⟩

private theorem horizon_le_fixed (c : ℝ) (hc : 0 < c) (w : ℝ → ℝ≥0∞)
    (hw : ∀ x, w x = fullStep c w x) (n : ℕ) (x : ℝ) :
    horizon c n |x| ≤ w x := by
  induction n generalizing x with
  | zero => exact bot_le
  | succ n ih =>
    by_cases hx : 1 < |x|
    · rw [hw x]
      simp only [horizon, compactStep, fullStep, if_pos hx]
      apply add_le_add_right
      apply le_iInf
      intro μ
      have hfinite (y : ℝ) : horizon c n y ≠ ∞ :=
        ((le_iSup (fun k => horizon c k y) n).trans_lt
          ((radial_bound c hc y).1.trans_lt (radial_bound c hc y).2)).ne
      obtain ⟨t, ht⟩ := restrict_signed c hc x μ (by linarith)
        (horizon_radius c n) (horizon_lsc c n) hfinite
      exact (iInf_le _ t).trans (ht.trans (lintegral_mono fun z => ih _))
    · simp [horizon, compactStep, hx]

end OMA_Helpers

open OMA.S_mo_462635 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_462635.main := by
  intro c hc
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hb := radial_bound c hc |x|
    rw [show explicitBound c |x| = explicitBound c x by simp [explicitBound, sq_abs]] at hb
    refine ⟨?_, hb⟩
    by_cases hx : 1 < |x|
    · obtain ⟨μ, hμ, hm⟩ := optimal c hc x hx
      rw [fullStep, if_pos hx, hμ,
        le_antisymm (le_iInf hm) (iInf_le (strokeCost c (value c) x) μ)]
    · simpa only [fullStep, if_neg hx, value] using radial_inside c |x| hx
  · intro x hx
    obtain ⟨μ, hm, _⟩ := optimal c hc x hx
    exact ⟨μ, hm⟩
  · intro w hw x
    exact iSup_le fun n => horizon_le_fixed c hc w hw n x
