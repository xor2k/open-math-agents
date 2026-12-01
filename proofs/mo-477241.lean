import OMAStatements.S_mo_477241

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace OMA_mo_477241

private noncomputable def pulse (δ u : ℝ) : ℝ :=
  (Icc 0 δ).indicator (fun _ => (1 : ℝ)) (Int.fract u)

private lemma pulse_measurable (δ x : ℝ) : Measurable (fun s : ℝ => pulse δ (s - x)) := by
  exact (measurable_const.indicator measurableSet_Icc).comp
    (measurable_id.sub_const x).fract

private lemma pulse_integrable (δ x a b : ℝ) :
    IntervalIntegrable (fun s => pulse δ (s - x)) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
    (pulse_measurable δ x).aestronglyMeasurable 1 (Eventually.of_forall fun s => ?_)
  by_cases h : Int.fract (s - x) ∈ Icc 0 δ <;> simp [pulse, h]

private noncomputable def drift (δ t x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, pulse δ (s - x)

private lemma drift_sub (δ a b x : ℝ) :
    drift δ b x - drift δ a x = ∫ s in a..b, pulse δ (s - x) :=
  intervalIntegral.integral_interval_sub_left (pulse_integrable δ x 0 b)
    (pulse_integrable δ x 0 a)

private lemma drift_continuous (δ t : ℝ) : Continuous (drift δ t) := by
  have hprim : Continuous (fun t => drift δ t 0) := by
    exact intervalIntegral.continuous_primitive (pulse_integrable δ 0) 0
  have heq (x : ℝ) : drift δ t x = drift δ (t - x) 0 - drift δ (-x) 0 := by
    rw [drift_sub, drift]
    simpa only [sub_zero, zero_sub] using
      (intervalIntegral.integral_comp_sub_right (f := pulse δ) (a := 0) (b := t) x)
  rw [show drift δ t = _ from funext heq]
  exact (hprim.comp (continuous_const.sub continuous_id)).sub
    (hprim.comp continuous_id.neg)

private lemma drift_period (δ t x : ℝ) (k : ℕ) :
    drift δ ((k : ℝ) + t) x - drift δ k x = drift δ t x := by
  rw [drift_sub, drift]
  have heq (s : ℝ) : pulse δ (s + (k : ℝ) - x) = pulse δ (s - x) := by
    rw [show s + (k : ℝ) - x = s - x + (k : ℝ) by ring]
    simp [pulse, Int.fract_add_natCast]
  simpa only [heq, zero_add, add_comm t (k : ℝ)] using
    (intervalIntegral.integral_comp_add_right (f := fun s => pulse δ (s - x))
      (a := 0) (b := t) (k : ℝ)).symm

/-- Immediately to one side of the earlier onset, the two pulses have different values. -/
private lemma pulse_separation {δ x y : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ c ≠ d ∧
      EqOn (fun s => pulse δ (s - x)) (fun _ => c) (Ioo a b) ∧
      EqOn (fun s => pulse δ (s - y)) (fun _ => d) (Ioo a b) := by
  have fract_neg {u : ℝ} (h₁ : -1 ≤ u) (h₂ : u < 0) : Int.fract u = u + 1 := by
    rw [← Int.fract_add_one u]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  by_cases h : δ ≤ x - y + 1
  · refine ⟨x, min y (x + δ), 1, 0, hx.1.le, lt_min hxy (by linarith),
      (min_le_left _ _).trans hy.2.le, one_ne_zero, ?_, ?_⟩
    · intro s hs
      have hs₁ : x < s := hs.1
      have hs₂ : s < x + δ := hs.2.trans_le (min_le_right _ _)
      have hf : Int.fract (s - x) = s - x :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      exact Set.indicator_of_mem (show Int.fract (s - x) ∈ Icc 0 δ by
        rw [hf]
        exact ⟨by linarith, by linarith⟩) _
    · intro s hs
      have hs₁ : x < s := hs.1
      have hs₂ : s < y := hs.2.trans_le (min_le_left _ _)
      have hf : Int.fract (s - y) = s - y + 1 :=
        fract_neg (by linarith [hx.1, hy.2]) (by linarith)
      exact Set.indicator_of_notMem (show Int.fract (s - y) ∉ Icc 0 δ by
        rw [hf]
        exact fun hm => (not_le_of_gt (by linarith : δ < s - y + 1)) hm.2) _
  · refine ⟨max 0 (x + δ - 1), x, 0, 1, le_max_left _ _,
      max_lt hx.1 (by linarith), hx.2.le, zero_ne_one, ?_, ?_⟩
    · intro s hs
      have hs₁ : x + δ - 1 < s := (le_max_right _ _).trans_lt hs.1
      have hs₂ : s < x := hs.2
      have hf : Int.fract (s - x) = s - x + 1 := fract_neg (by linarith) (by linarith)
      exact Set.indicator_of_notMem (show Int.fract (s - x) ∉ Icc 0 δ by
        rw [hf]
        exact fun hm => (not_le_of_gt (by linarith : δ < s - x + 1)) hm.2) _
    · intro s hs
      have hs₁ : 0 < s := (le_max_left _ _).trans_lt hs.1
      have hs₂ : s < x := hs.2
      have hf : Int.fract (s - y) = s - y + 1 :=
        fract_neg (by linarith [hy.2]) (by linarith)
      exact Set.indicator_of_mem (show Int.fract (s - y) ∈ Icc 0 δ by
        rw [hf]
        exact ⟨by linarith [hy.2], by linarith [lt_of_not_ge h]⟩) _

private abbrev RationalTime := Ioo (0 : ℚ) 1

private def rationalTime (r : RationalTime) : ℝ≥0 :=
  ⟨(r.1 : ℝ), by exact_mod_cast r.2.1.le⟩

private noncomputable def driftTrace (δ x : ℝ) (r : RationalTime) : ℝ :=
  drift δ (rationalTime r) x

/-- The integrated pulse on rational times within one period determines its interior phase. -/
private lemma driftTrace_injOn {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    InjOn (driftTrace δ) (Ioo (0 : ℝ) 1) := by
  have ordered {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
      (hxy : x < y) (heq : driftTrace δ x = driftTrace δ y) : False := by
    obtain ⟨a, b, c, d, ha, hab, hb, hcd, hc, hd⟩ := pulse_separation hδ hδ' hx hy hxy
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
    have hr (r : ℚ) (har : a < (r : ℝ)) (hrb : (r : ℝ) < b) : r ∈ RationalTime := by
      refine ⟨?_, ?_⟩
      · exact_mod_cast ha.trans_lt har
      · exact_mod_cast hrb.trans_le hb
    have he (r : ℚ) (h : r ∈ RationalTime) : drift δ (r : ℝ) x = drift δ (r : ℝ) y :=
      congrFun heq ⟨r, h⟩
    have he' : (∫ s in (p : ℝ)..(q : ℝ), pulse δ (s - x)) =
        ∫ s in (p : ℝ)..(q : ℝ), pulse δ (s - y) := by
      rw [← drift_sub, ← drift_sub, he p (hr p hap hpb), he q (hr q (hap.trans hpq) hqb)]
    have hs : Ioo (p : ℝ) (q : ℝ) ⊆ Ioo a b := Ioo_subset_Ioo hap.le hqb.le
    rw [intervalIntegral.integral_congr_Ioo_of_le hpq.le (hc.mono hs),
      intervalIntegral.integral_congr_Ioo_of_le hpq.le (hd.mono hs),
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      at he'
    exact hcd (mul_left_cancel₀ (sub_pos.mpr hpq).ne' he')
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (ordered hx hy h he).elim
  · exact h
  · exact (ordered hy hx h he.symm).elim

private lemma brownian_average {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {r : ℝ≥0} (hr : r ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, (W ((k : ℝ≥0) + r) ω - W k ω)) / (n : ℝ)) atTop (𝓝 0) := by
  let Z (k : ℕ) (ω : Ω) : ℝ := W ((k : ℝ≥0) + r) ω - W k ω
  have hZ k : HasLaw (Z k) (gaussianReal 0 r) P :=
    (hW.toIsPreBrownianReal.shift k).hasLaw_eval r
  have hpair : Pairwise (fun i j => IndepFun (Z i) (Z j) P) := by
    have ordered (i j : ℕ) (hij : i < j) : IndepFun (Z i) (Z j) P := by
      have hij' : (i : ℝ≥0) + r ≤ j := calc
        _ ≤ (i : ℝ≥0) + 1 := add_le_add_right hr _
        _ = ((i + 1 : ℕ) : ℝ≥0) := by norm_cast
        _ ≤ (j : ℝ≥0) := by exact_mod_cast hij
      let a : Iic (j : ℝ≥0) := ⟨(i : ℝ≥0) + r, hij'⟩
      let b : Iic (j : ℝ≥0) := ⟨i, (le_add_of_nonneg_right (by positivity : 0 ≤ r)).trans hij'⟩
      exact ((hW.toIsPreBrownianReal.indepFun_shift (j : ℝ≥0)).comp
        (measurable_pi_apply r) ((measurable_pi_apply a).sub (measurable_pi_apply b))).symm
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered i j h
    · exact (ordered j i h).symm
  have hmean : ∫ ω, Z 0 ω ∂P = 0 := by
    rw [(hZ 0).integral_eq, integral_id_gaussianReal]
  simpa only [Z, hmean] using
    strong_law_ae_real Z (hZ 0).hasGaussianLaw.integrable hpair
      (fun i => (hZ i).identDistrib (hZ 0))

open OMA.S_mo_477241 (Ysol natFilt)

private noncomputable def observationAverage {Ω : Type} (Y : ℝ≥0 → Ω → ℝ)
    (A : ℝ) (r : RationalTime) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, (Y ((k : ℝ≥0) + rationalTime r) ω - Y k ω)) / (n : ℝ) / A

private lemma observationAverage_tendsto {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {A σ δ : ℝ} (hA : A ≠ 0)
    (hW : IsBrownianReal W P) (r : RationalTime) :
    ∀ᵐ ω ∂P, Tendsto (fun n => observationAverage (Ysol X W A σ δ) A r n ω) atTop
      (𝓝 (driftTrace δ (X ω) r)) := by
  let t := rationalTime r
  have ht : t ≤ 1 := by
    change (r.1 : ℝ) ≤ 1
    exact_mod_cast r.2.2.le
  filter_upwards [brownian_average hW ht] with ω hω
  have hinc (k : ℕ) : Ysol X W A σ δ ((k : ℝ≥0) + t) ω - Ysol X W A σ δ k ω =
      A * driftTrace δ (X ω) r + σ * (W ((k : ℝ≥0) + t) ω - W k ω) := by
    change (A * drift δ (((k : ℝ≥0) + t : ℝ≥0) : ℝ) (X ω) + σ * W ((k : ℝ≥0) + t) ω) -
      (A * drift δ (k : ℝ≥0) (X ω) + σ * W k ω) = _
    push_cast
    rw [show driftTrace δ (X ω) r = _ from (drift_period δ t (X ω) k).symm]
    ring
  have hev : (fun n : ℕ => observationAverage (Ysol X W A σ δ) A r n ω) =ᶠ[atTop]
      (fun n => driftTrace δ (X ω) r + (σ / A) *
        ((∑ k ∈ Finset.range n, (W ((k : ℝ≥0) + t) ω - W k ω)) / (n : ℝ))) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [observationAverage, ← show t = rationalTime r from rfl, hinc,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hA, hn']
  refine Tendsto.congr' hev.symm ?_
  simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hω.const_mul (σ / A))

/-- The limits of the period averages give a measurable reconstruction of the phase. -/
private lemma phase_aestronglyMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} {A σ δ : ℝ} (hA : A ≠ 0)
    (hδ : 0 < δ) (hδ' : δ < 1) (hW : IsBrownianReal W P)
    (hX : ∀ᵐ ω ∂P, X ω ∈ Ioo (0 : ℝ) 1) {m : MeasurableSpace Ω}
    (hY : ∀ t, Measurable[m] (Ysol X W A σ δ t)) : AEStronglyMeasurable[m] X P := by
  have hcont : Continuous (driftTrace δ) :=
    continuous_pi fun r => drift_continuous δ (rationalTime r)
  have hemb := hcont.continuousOn.measurableEmbedding measurableSet_Ioo (driftTrace_injOn hδ hδ')
  obtain ⟨decode, hdecode, hleft⟩ :=
    hemb.exists_measurable_extend measurable_subtype_coe (fun _ => ⟨(0 : ℝ)⟩)
  have hobs (r : RationalTime) (n : ℕ) :
      Measurable[m] (observationAverage (Ysol X W A σ δ) A r n) := by
    unfold observationAverage
    exact ((Finset.measurable_sum _ fun k _ => (hY _).sub (hY _)).div_const _).div_const _
  let F (ω : Ω) (r : RationalTime) :=
    limUnder atTop (fun n => observationAverage (Ysol X W A σ δ) A r n ω)
  have hF : Measurable[m] F :=
    measurable_pi_lambda _ fun r =>
      (StronglyMeasurable.limUnder (l := atTop) fun n => (hobs r n).stronglyMeasurable).measurable
  refine ⟨decode ∘ F, (hdecode.comp hF).stronglyMeasurable, ?_⟩
  have hlim := ae_all_iff.mpr (fun r =>
    @observationAverage_tendsto Ω mΩ P X W A σ δ hA hW r)
  filter_upwards [hX, hlim] with ω hω hL
  have he : F ω = driftTrace δ (X ω) := funext fun r => (hL r).limUnder_eq
  change X ω = decode (F ω)
  rw [he]
  exact (congrFun hleft ⟨X ω, hω⟩).symm

private def observationFiltration {Ω : Type} [m : MeasurableSpace Ω]
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable (Y t)) {τ : ℕ → ℝ≥0} (hτ : Monotone τ) :
    Filtration ℕ m where
  seq n := natFilt Y (τ n)
  mono' i j hij := by
    simp only [natFilt]
    exact iSup_le fun t => iSup_le fun ht =>
      le_iSup_of_le t (le_iSup (fun _ : t ≤ τ j => MeasurableSpace.comap (Y t) (borel ℝ))
        (ht.trans (hτ hij)))
  le' n := by
    unfold natFilt
    exact iSup_le fun t => iSup_le fun _ => (hY t).comap_le

end OMA_mo_477241

open OMA_mo_477241 in
open OMA.S_mo_477241 (Ysol natFilt) in
theorem OMA.solution : type_of% @OMA.S_mo_477241.main := by
  intro Ω mΩ P hP X W A σ δ hδ hδ' hA _hσ hX hXlaw hWmeas hW _hind τ hτ hτlim
  have hXopen : ∀ᵐ ω ∂P, X ω ∈ Ioo (0 : ℝ) 1 := by
    apply (hXlaw.ae_iff measurableSet_Ioo.mem).mpr
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hXi : Integrable X P := by
    refine (integrable_const (1 : ℝ)).mono hX.aestronglyMeasurable ?_
    filter_upwards [hXopen] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1.le, norm_one]
    exact hω.2.le
  let Y := Ysol X W A σ δ
  have hY (t : ℝ≥0) : Measurable (Y t) :=
    (((drift_continuous δ t).measurable.comp hX).const_mul A).add ((hWmeas t).const_mul σ)
  let ℱ := observationFiltration hY hτ
  have hYlim (t : ℝ≥0) : Measurable[⨆ n, ℱ n] (Y t) := by
    obtain ⟨n, hn⟩ := (hτlim.eventually (eventually_ge_atTop t)).exists
    apply Measurable.of_comap_le
    refine le_trans ?_ (le_iSup (fun n => ℱ n) n)
    change _ ≤ natFilt Y (τ n)
    unfold natFilt
    exact le_iSup_of_le t (le_iSup (fun _ : t ≤ τ n => MeasurableSpace.comap (Y t) (borel ℝ)) hn)
  have hXm : AEStronglyMeasurable[⨆ n, ℱ n] X P :=
    phase_aestronglyMeasurable hA.ne' hδ hδ' hW hXopen hYlim
  have hle : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  have hce := condExp_of_aestronglyMeasurable' hle hXm hXi
  change (∀ᵐ ω ∂P, Tendsto (fun n => (P[X | ℱ n]) ω) atTop (𝓝 (X ω))) ∧
    Tendsto (fun n => ∫ ω, |(P[X | ℱ n]) ω - X ω| ∂P) atTop (𝓝 0)
  constructor
  · filter_upwards [MeasureTheory.tendsto_ae_condExp (ℱ := ℱ) (μ := P) X, hce] with ω hω he
    simpa only [he] using hω
  · have hLp := MeasureTheory.tendsto_eLpNorm_condExp (ℱ := ℱ) (μ := P) X
    have he (n : ℕ) : eLpNorm (P[X | ℱ n] - P[X | ⨆ n, ℱ n]) 1 P =
        eLpNorm (P[X | ℱ n] - X) 1 P :=
      eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hce)
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hLp.congr he)).congr ?_
    intro n
    change (eLpNorm (P[X | ℱ n] - X) 1 P).toReal = ∫ ω, |(P[X | ℱ n]) ω - X ω| ∂P
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm
      (integrable_condExp.sub hXi).aestronglyMeasurable]
    rfl
