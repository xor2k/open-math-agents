import OMAStatements.S_mo_173212

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

namespace OMA.Mo173212

private noncomputable def box (v : ℝ) : Measure ℝ := volume.restrict (Icc 0 v)

private noncomputable def kernel (e x y : ℝ) : ℝ := e * |x - y| ^ (e - 1)

private lemma kernel_nonneg {e : ℝ} (he : 0 ≤ e) (x y : ℝ) :
    0 ≤ kernel e x y := by unfold kernel; positivity

private lemma kernel_swap (e x y : ℝ) : kernel e x y = kernel e y x := by
  simp only [kernel, abs_sub_comm x y]

private lemma kernel_measurable (e : ℝ) : Measurable (fun z : ℝ × ℝ => kernel e z.1 z.2) := by
  unfold kernel
  fun_prop

private lemma kernel_interval {e x L : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hL : x ≤ L) :
    IntervalIntegrable (kernel e x) volume 0 L := by
  have hr : -1 < e - 1 := by linarith
  have h₁ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) hr).comp_sub_left x
  have h₂ := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L - x) hr).comp_sub_right x
  simp only [sub_self, sub_zero] at h₁
  rw [zero_add, sub_add_cancel] at h₂
  have hleft : IntervalIntegrable (fun y => |x - y| ^ (e - 1)) volume 0 x := by
    refine h₁.symm.congr_uIoo fun y hy => ?_
    rw [uIoo_of_le hx] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2.le)]
  have hright : IntervalIntegrable (fun y => |x - y| ^ (e - 1)) volume x L := by
    refine h₂.congr_uIoo fun y hy => ?_
    rw [uIoo_of_le hL] at hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
  exact (hleft.trans hright).const_mul e

private lemma kernel_left {e x u v : ℝ} (he : 0 < e) (huv : u ≤ v) (hvx : v ≤ x) :
    (∫ y in u..v, kernel e x y) = (x - u) ^ e - (x - v) ^ e := by
  unfold kernel
  rw [intervalIntegral.integral_const_mul]
  have h : (∫ y in u..v, |x - y| ^ (e - 1)) = ∫ y in u..v, (x - y) ^ (e - 1) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le huv] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hvx))]
  rw [h, intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (e - 1)),
    integral_rpow (Or.inl (show -1 < e - 1 by linarith))]
  rw [show e - 1 + 1 = e by ring]
  field_simp

private lemma kernel_right {e x u v : ℝ} (he : 0 < e) (huv : u ≤ v) (hxu : x ≤ u) :
    (∫ y in u..v, kernel e x y) = (v - x) ^ e - (u - x) ^ e := by
  unfold kernel
  rw [intervalIntegral.integral_const_mul]
  have h : (∫ y in u..v, |x - y| ^ (e - 1)) = ∫ y in u..v, (y - x) ^ (e - 1) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le huv] at hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hxu.trans hy.1))]
  rw [h, intervalIntegral.integral_comp_sub_right (fun y : ℝ => y ^ (e - 1)),
    integral_rpow (Or.inl (show -1 < e - 1 by linarith))]
  rw [show e - 1 + 1 = e by ring]
  field_simp

private lemma kernel_on {e x v : ℝ} (he : 0 < e) (hx : 0 ≤ x) (_hv : 0 ≤ v) :
    Integrable (kernel e x) (box v) := by
  apply Integrable.mono_measure
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (hx.trans (le_max_left x v))).mp
      (kernel_interval he hx (le_max_left x v)))
  exact Measure.restrict_mono (Icc_subset_Icc le_rfl (le_max_right x v)) le_rfl

private lemma kernel_integral {e x v : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (∫ y, kernel e x y ∂box v) =
      if x ≤ v then x ^ e + (v - x) ^ e else x ^ e - (x - v) ^ e := by
  rw [box, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv]
  by_cases h : x ≤ v
  · rw [if_pos h, ← intervalIntegral.integral_add_adjacent_intervals
        ((kernel_interval he hx le_rfl))
        (show IntervalIntegrable (kernel e x) volume x v from
          (kernel_interval he hx le_rfl).symm.trans (kernel_interval he hx h)),
      kernel_left he hx le_rfl, kernel_right he h le_rfl, sub_zero, sub_self,
      Real.zero_rpow he.ne', sub_zero, sub_zero]
  · rw [if_neg h, kernel_left he hv (le_of_not_ge h), sub_zero]

private instance (v : ℝ) : IsFiniteMeasure (box v) := by
  constructor
  simp [box, Real.volume_Icc]

private instance (v : ℝ) : NullSingletonClass (box v) := by
  delta box
  infer_instance

private lemma kernel_integral_le {e x v R : ℝ} (he : 0 < e)
    (hx : x ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    (∫ y, kernel e x y ∂box v) ≤ 2 * R ^ e := by
  rw [kernel_integral he hx.1 hv.1]
  have h₁ := Real.rpow_le_rpow hx.1 hx.2 he.le
  have hR : 0 ≤ R ^ e := Real.rpow_nonneg (hx.1.trans hx.2) _
  split_ifs with h
  · have h₂ : (v - x) ^ e ≤ R ^ e :=
      Real.rpow_le_rpow (sub_nonneg.mpr h) (by linarith [hv.2, hx.1]) he.le
    linarith
  · have h₂ : 0 ≤ (x - v) ^ e := Real.rpow_nonneg (sub_nonneg.mpr (le_of_not_ge h)) _
    linarith

/-- The normalized kernel on each odd edge defines a measure on the two endpoint intervals. -/
private noncomputable def pairMeasure (e u v : ℝ) : Measure (ℝ × ℝ) :=
  ((box u).prod (box v)).withDensity (fun z => ENNReal.ofReal (kernel e z.1 z.2))

private lemma fst_pairMeasure_le {e u v R : ℝ} (he : 0 < e)
    (hu : u ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    (pairMeasure e u v).map Prod.fst ≤ ENNReal.ofReal (2 * R ^ e) • box u := by
  apply Measure.le_iff.2
  intro s hs
  rw [Measure.map_apply measurable_fst hs, pairMeasure]
  have hset : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext; simp
  rw [hset, withDensity_apply _ (hs.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ (by
      exact (kernel_measurable e).ennreal_ofReal.aemeasurable),
    Measure.smul_apply, smul_eq_mul, ← Measure.restrict_apply_univ, ← lintegral_const (μ := (box u).restrict s)]
  apply lintegral_mono_ae
  filter_upwards [ae_mono (Measure.restrict_le_self (μ := box u) (s := s))
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := u)))] with x hx
  have hxR : x ∈ Icc 0 R := ⟨hx.1, hx.2.trans hu.2⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_on he hx.1 hv.1)
    (Eventually.of_forall (kernel_nonneg he.le x))]
  exact ENNReal.ofReal_le_ofReal (kernel_integral_le he hxR hv)

private lemma swap_pairMeasure (e u v : ℝ) :
    (pairMeasure e u v).map Prod.swap = pairMeasure e v u := by
  ext s hs
  rw [Measure.map_apply measurable_swap hs, pairMeasure, pairMeasure,
    withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_swap hs), ← lintegral_indicator hs,
    ← Measure.prod_swap (μ := box u) (ν := box v), lintegral_map (Measurable.indicator
      (kernel_measurable e).ennreal_ofReal hs) measurable_swap]
  apply lintegral_congr
  intro z
  by_cases hz : Prod.swap z ∈ s
  · simp [hz, kernel_swap e z.1 z.2]
  · simp [hz]

private lemma snd_pairMeasure_le {e u v R : ℝ} (he : 0 < e)
    (hu : u ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    (pairMeasure e u v).map Prod.snd ≤ ENNReal.ofReal (2 * R ^ e) • box v := by
  have h := fst_pairMeasure_le he hv hu
  rwa [← swap_pairMeasure e u v, Measure.map_map measurable_fst measurable_swap] at h

private lemma finite_pairMeasure {e u v : ℝ} (he : 0 < e) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsFiniteMeasure (pairMeasure e u v) := by
  constructor
  have h := fst_pairMeasure_le he (R := max u v) ⟨hu, le_max_left _ _⟩ ⟨hv, le_max_right _ _⟩ univ
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.smul_apply, smul_eq_mul] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

private lemma pairMeasure_real {e u v : ℝ} (he : 0 < e) (_hu : 0 ≤ u) (hv : 0 ≤ v) :
    (pairMeasure e u v).real univ = ∫ x, (∫ y, kernel e x y ∂box v) ∂box u := by
  rw [measureReal_def, pairMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_prod _ (kernel_measurable e).ennreal_ofReal.aemeasurable]
  rw [← integral_toReal (by exact
    ((kernel_measurable e).ennreal_ofReal.lintegral_prod_right').aemeasurable) (by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := (0 : ℝ)) (b := u))] with x hx
    rw [← ofReal_integral_eq_lintegral_ofReal (kernel_on he hx.1 hv)
      (Eventually.of_forall (kernel_nonneg he.le x))]
    exact ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := u))]
    with x hx
  rw [← ofReal_integral_eq_lintegral_ofReal (kernel_on he hx.1 hv)
    (Eventually.of_forall (kernel_nonneg he.le x)), ENNReal.toReal_ofReal
    (integral_nonneg (kernel_nonneg he.le x))]

/-- Away from the endpoints, the inner integral tends to twice the indicator of the shorter interval. -/
private lemma pairMeasure_limit {u v R : ℝ} (hR : 1 ≤ R)
    (hu : u ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    Tendsto (fun e => (pairMeasure e u v).real univ) (𝓝[Set.Ioi 0] 0)
      (𝓝 (u + v - |v - u|)) := by
  let F : ℝ → ℝ → ℝ := fun e x => ∫ y, kernel e x y ∂box v
  let g : ℝ → ℝ := (Iio v).indicator (fun _ => 2)
  have hePos : ∀ᶠ e : ℝ in 𝓝[Ioi 0] 0, 0 < e := self_mem_nhdsWithin
  have heOne : ∀ᶠ e : ℝ in 𝓝[Ioi 0] 0, e ≤ 1 :=
    (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have huAE : ∀ᵐ x ∂box u, x ∈ Icc 0 u := ae_restrict_mem measurableSet_Icc
  have hlim : Tendsto (fun e => ∫ x, F e x ∂box u) (𝓝[Ioi 0] 0)
      (𝓝 (∫ x, g x ∂box u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * R)
      (Eventually.of_forall fun e => (kernel_measurable e).aestronglyMeasurable.integral_prod_right')
      ?_ (integrable_const _) ?_
    · filter_upwards [hePos, heOne] with e he he'
      filter_upwards [huAE] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (kernel_nonneg he.le x))]
      exact (kernel_integral_le he ⟨hx.1, hx.2.trans hu.2⟩ hv).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hR he') (by norm_num))
    · have hcont {r : ℝ} (hr : 0 < r) :
          Tendsto (fun e : ℝ => r ^ e) (𝓝[Ioi 0] 0) (𝓝 1) := by
        simpa using ((Real.continuous_const_rpow hr.ne').tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      filter_upwards [huAE, (box u).ae_ne 0, (box u).ae_ne v] with x hx hx0 hxv
      have hxp := hcont (lt_of_le_of_ne hx.1 hx0.symm)
      rcases lt_or_gt_of_ne hxv with hlt | hgt
      · simp only [g, indicator_of_mem (mem_Iio.mpr hlt)]
        have h := hxp.add (hcont (sub_pos.mpr hlt))
        rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
        refine h.congr' ?_
        filter_upwards [hePos] with e he using
          (kernel_integral he hx.1 hv.1).trans (if_pos hlt.le) |>.symm
      · simp only [g, indicator_of_notMem (show x ∉ Iio v from not_lt.mpr hgt.le)]
        have h := hxp.sub (hcont (sub_pos.mpr hgt))
        rw [sub_self] at h
        refine h.congr' ?_
        filter_upwards [hePos] with e he using
          (kernel_integral he hx.1 hv.1).trans (if_neg (not_le.mpr hgt)) |>.symm
  have hg : (∫ x, g x ∂box u) = u + v - |v - u| := by
    dsimp only [g]
    rw [integral_indicator measurableSet_Iio, integral_const, smul_eq_mul, measureReal_def, box,
      Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iio]
    rcases le_or_gt u v with h | h
    · have hset : Iio v ∩ Icc 0 u = Ico 0 u ∪ (Iio v ∩ {u}) := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_union, mem_Ico, mem_singleton_iff]
        constructor
        · rintro ⟨hx, hx₀, hxu⟩
          rcases lt_or_eq_of_le hxu with hh | hh
          · exact Or.inl ⟨hx₀, hh⟩
          · exact Or.inr ⟨hx, hh⟩
        · rintro (⟨hx₀, hxu⟩ | ⟨hx, rfl⟩)
          · exact ⟨hxu.trans_le h, hx₀, hxu.le⟩
          · exact ⟨hx, hu.1, le_rfl⟩
      have hnull : volume (Iio v ∩ {u}) = 0 :=
        measure_mono_null inter_subset_right (measure_singleton u)
      rw [hset, measure_congr (union_ae_eq_left_of_ae_eq_empty (s := Ico 0 u) (ae_eq_empty.mpr hnull)),
        Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hu.1, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have hset : Iio v ∩ Icc 0 u = Ico 0 v := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, (hx.2.trans h).le⟩⟩
      rw [hset, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hv.1,
        abs_of_neg (sub_neg.mpr h)]
      ring
  rw [hg] at hlim
  refine hlim.congr' ?_
  filter_upwards [hePos] with e he using (pairMeasure_real he hu.1 hv.1).symm

private lemma kernel_integrable {e R : ℝ} (he : 0 < e) (hR : 0 ≤ R) :
    Integrable (fun z : ℝ × ℝ => kernel e z.1 z.2) ((box R).prod (box R)) := by
  have hm := (kernel_measurable e).aestronglyMeasurable
    (μ := (box R).prod (box R))
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := R))]
      with x hx using kernel_on he hx.1 hR
  · refine (integrable_const (2 * R ^ e)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := R))]
      with x hx
    change ‖∫ y, ‖kernel e x y‖ ∂box R‖ ≤ _
    have hnorm : (fun y => ‖kernel e x y‖) = kernel e x :=
      funext fun y => Real.norm_eq_abs _ |>.trans (abs_of_nonneg (kernel_nonneg he.le x y))
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (kernel_nonneg he.le x))]
    exact kernel_integral_le he hx ⟨hR, le_rfl⟩

private noncomputable def envelope (z : ℝ × ℝ) : ℝ :=
  1 + |z.1 - z.2| ^ (1 / 2 : ℝ) + |z.1 - z.2| ^ (-1 / 2 : ℝ)

private lemma envelope_nonneg (z : ℝ × ℝ) : 0 ≤ envelope z := by unfold envelope; positivity

private lemma envelope_measurable : Measurable envelope := by unfold envelope; fun_prop

private lemma envelope_integrable {R : ℝ} (hR : 0 ≤ R) :
    Integrable envelope ((box R).prod (box R)) := by
  have hp := (kernel_integrable (show (0 : ℝ) < 3 / 2 by norm_num) hR).const_mul (2 / 3)
  have hm := (kernel_integrable (show (0 : ℝ) < 1 / 2 by norm_num) hR).const_mul 2
  have h₁ : Integrable (fun z : ℝ × ℝ => |z.1 - z.2| ^ (1 / 2 : ℝ))
      ((box R).prod (box R)) := by
    refine hp.congr (Eventually.of_forall fun z => ?_)
    simp only [kernel, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    ring
  have h₂ : Integrable (fun z : ℝ × ℝ => |z.1 - z.2| ^ (-1 / 2 : ℝ))
      ((box R).prod (box R)) := by
    refine hm.congr (Eventually.of_forall fun z => ?_)
    simp only [kernel, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    ring
  exact ((integrable_const 1).add h₁).add h₂

private lemma box_mono {u v : ℝ} (h : u ≤ v) : box u ≤ box v :=
  Measure.restrict_mono (Icc_subset_Icc le_rfl h) le_rfl

private lemma kernel_integrable_rect {e u v R : ℝ} (he : 0 < e) (hR : 0 ≤ R)
    (hu : u ≤ R) (hv : v ≤ R) :
    Integrable (fun z : ℝ × ℝ => kernel e z.1 z.2) ((box u).prod (box v)) :=
  (kernel_integrable he hR).mono_measure (Measure.prod_mono (box_mono hu) (box_mono hv))

private lemma pi_density {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] (w : ι → X → ℝ)
    (hp : ∀ i x, 0 ≤ w i x)
    (hi : ∀ i, Integrable (w i) (μ i))
    [∀ i, IsFiniteMeasure ((μ i).withDensity (fun x => ENNReal.ofReal (w i x)))] :
    Measure.pi (fun i => (μ i).withDensity (fun x => ENNReal.ofReal (w i x))) =
      (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, w i (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have h (i : ι) : Integrable (w i) ((μ i).restrict (s i)) := (hi i).restrict
  classical
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod h)
    (Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hp i (x i)))),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (hp i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (h i) (Eventually.of_forall (hp i))

private lemma two_eval_map {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    (Measure.pi μ).map (fun x => (x i, x j)) =
      (∏ k ∈ (Finset.univ.erase i).erase j, μ k univ) • (μ i).prod (μ j) := by
  let c := ∏ k ∈ (Finset.univ.erase i).erase j, μ k univ
  have hc : c ≠ ∞ := ENNReal.prod_ne_top (by finiteness)
  let : IsFiniteMeasure (c • μ i) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  change _ = c • _
  rw [← Measure.prod_smul_left]
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (by fun_prop) (hs.prod ht), Measure.smul_apply, smul_eq_mul]
  let S : ι → Set X := fun k => if k = i then s else if k = j then t else univ
  have hS : (fun x : ι → X => (x i, x j)) ⁻¹' (s ×ˢ t) = univ.pi S := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨hi, hj⟩ k
      by_cases hki : k = i
      · simpa [S, hki] using hi
      · by_cases hkj : k = j
        · rw [show S k = t by simp only [S, if_neg hki, if_pos hkj]]
          rwa [hkj]
        · simp [S, hki, hkj]
    · intro h
      exact ⟨by simpa [S] using h i, by simpa [S, hij.symm] using h j⟩
  rw [hS, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have he : (∏ k ∈ (Finset.univ.erase i).erase j, μ k (S k)) = c := by
    apply Finset.prod_congr rfl
    intro k hk
    have hj := (Finset.mem_erase.mp hk).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [S, hi, hj]
  rw [he]
  simp [S, hij.symm, mul_right_comm]

private lemma smul_measure_le_smul {X : Type*} [MeasurableSpace X] {c d : ℝ≥0∞}
    {μ ν : Measure X} (hcd : c ≤ d) (hμν : μ ≤ ν) : c • μ ≤ d • ν := by
  refine Measure.le_iff'.2 fun s => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hcd (hμν s)

private lemma cross_dom {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {D : ℝ≥0∞} (hD : D ≠ ∞)
    (hf : ∀ i, (μ i).map Prod.fst ≤ D • ρ)
    (hs : ∀ i, (μ i).map Prod.snd ≤ D • ρ)
    {i j : ι} (hij : i ≠ j) :
    (Measure.pi μ).map (fun x => ((x i).1, (x j).2)) ≤
      ((∏ _k ∈ (Finset.univ.erase i).erase j, D * ρ univ) * (D * D)) • (ρ.prod ρ) := by
  have : Fact (D ≠ ∞) := ⟨hD⟩
  have hm (k : ι) : μ k univ ≤ D * ρ univ := by
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ, Measure.smul_apply] using hf k univ
  have hmap : (fun x : ι → ℝ × ℝ => ((x i).1, (x j).2)) =
      Prod.map Prod.fst Prod.snd ∘ (fun x => (x i, x j)) := rfl
  rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop), two_eval_map μ hij,
    Measure.map_smul, ← Measure.map_prod_map _ _ measurable_fst measurable_snd]
  calc
    _ ≤ (∏ _k ∈ (Finset.univ.erase i).erase j, D * ρ univ) • ((D • ρ).prod (D • ρ)) :=
      smul_measure_le_smul (Finset.prod_le_prod' (fun k _ => hm k))
        (Measure.prod_mono (hf i) (hs j))
    _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, ← mul_smul, ← mul_smul, mul_assoc]

private lemma exp_abs_sub_one (z : ℝ) : |Real.exp z - 1| ≤ Real.exp |z| - 1 := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h))]
  · rw [abs_of_neg h, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h.le))]
    linarith [Real.add_one_le_exp z, Real.add_one_le_exp (-z)]

/-- The largest absolute logarithm controls the exponential of the sum of logarithms. -/
private lemma power_product_bound {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (a : ℝ) (ha : 2 * (n : ℝ) * |a| ≤ 1) :
    |(∏ i, d i ^ a) - 1| ≤ (2 * (n : ℝ) * |a|) *
      ∑ i, (1 + d i ^ (1 / 2 : ℝ) + d i ^ (-1 / 2 : ℝ)) := by
  let L := ∑ i, Real.log (d i)
  let θ := 2 * (n : ℝ) * |a|
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => |Real.log (d i)|) huniv
  let r := |Real.log (d k)| / 2
  have hsum : |L| ≤ (n : ℝ) * |Real.log (d k)| := calc
    _ ≤ ∑ i, |Real.log (d i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, |Real.log (d k)| :=
      Finset.sum_le_sum (fun i hi => hmax i hi)
    _ = _ := by simp
  have hz : |a * L| ≤ θ * r := by
    rw [abs_mul]
    calc
      _ ≤ |a| * ((n : ℝ) * |Real.log (d k)|) := mul_le_mul_of_nonneg_left hsum (abs_nonneg a)
      _ = θ * r := by dsimp [θ, r]; ring
  have hcv := convexOn_exp.2 (x := r) (y := 0) (mem_univ _) (mem_univ _)
    hθ (show 0 ≤ 1 - θ by linarith [ha]) (show θ + (1 - θ) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hcv
  have hprod : (∏ i, d i ^ a) = Real.exp (a * L) := by
    rw [show a * L = ∑ i, (Real.log (d i) * a) by
      change a * (∑ i, Real.log (d i)) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Real.rpow_def_of_pos (hd i) a
  have hexp : Real.exp r ≤ 1 + d k ^ (1 / 2 : ℝ) + d k ^ (-1 / 2 : ℝ) := by
    have hp := Real.rpow_pos_of_pos (hd k) (1 / 2 : ℝ)
    have hm := Real.rpow_pos_of_pos (hd k) (-1 / 2 : ℝ)
    rcases le_or_gt 0 (Real.log (d k)) with h | h
    · have heq : r = Real.log (d k) * (1 / 2 : ℝ) := by
        dsimp [r]; rw [abs_of_nonneg h]; ring
      rw [heq, ← Real.rpow_def_of_pos (hd k)]
      linarith
    · have heq : r = Real.log (d k) * (-1 / 2 : ℝ) := by
        dsimp [r]; rw [abs_of_neg h]; ring
      rw [heq, ← Real.rpow_def_of_pos (hd k)]
      linarith
  rw [hprod]
  calc
    _ ≤ Real.exp |a * L| - 1 := exp_abs_sub_one _
    _ ≤ Real.exp (θ * r) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hz) _
    _ ≤ θ * Real.exp r := by linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (hexp.trans ?_) hθ
      exact Finset.single_le_sum
        (f := fun i : Fin n => 1 + d i ^ (1 / 2 : ℝ) + d i ^ (-1 / 2 : ℝ))
        (fun i _ => by have := hd i; positivity) hk

private lemma pair_uniform {e u v R : ℝ} (he : e ∈ Ioc 0 1) (hR : 1 ≤ R)
    (hu : u ∈ Icc 0 R) (hv : v ∈ Icc 0 R) :
    (pairMeasure e u v).map Prod.fst ≤ ENNReal.ofReal (2 * R) • box R ∧
    (pairMeasure e u v).map Prod.snd ≤ ENNReal.ofReal (2 * R) • box R := by
  have h := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le hR he.2) (show (0 : ℝ) ≤ 2 by norm_num))
  exact ⟨(fst_pairMeasure_le he.1 hu hv).trans
      (smul_measure_le_smul h (box_mono hu.2)),
    (snd_pairMeasure_le he.1 hu hv).trans
      (smul_measure_le_smul h (box_mono hv.2))⟩

private noncomputable def cross {n : ℕ} (p : Fin n → Fin n) (i : Fin n)
    (x : Fin n → ℝ × ℝ) : ℝ × ℝ := ((x i).1, (x (p i)).2)

private noncomputable def evenWeight {n : ℕ} (p : Fin n → Fin n) (a : ℝ)
    (x : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i, |(cross p i x).1 - (cross p i x).2| ^ a

private lemma cross_measurable {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    Measurable (cross p i) := by unfold cross; fun_prop

private lemma evenWeight_measurable {n : ℕ} (p : Fin n → Fin n) (a : ℝ) :
    Measurable (evenWeight p a) := by
  unfold evenWeight
  exact Finset.measurable_prod _ fun i _ =>
    (((measurable_fst.comp (cross_measurable p i)).sub
      (measurable_snd.comp (cross_measurable p i))).abs).pow_const _

private noncomputable def cycleMeasure {n : ℕ} (e : ℝ) (u v : Fin n → ℝ) :
    Measure (Fin n → ℝ × ℝ) := Measure.pi (fun i => pairMeasure e (u i) (v i))

/-- Each even edge joins different pairs, so its envelope is integrable against uniformly bounded marginals. -/
private lemma evenWeight_error {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : ∀ i, i ≠ p i) {R : ℝ} (hR : 1 ≤ R) (u v : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc 0 R) (hv : ∀ i, v i ∈ Icc 0 R) :
    ∃ K : ℝ, ∀ e ∈ Ioc (0 : ℝ) 1, ∀ a : ℝ, 2 * (n : ℝ) * |a| ≤ 1 →
      |(∫ x, evenWeight p a x ∂cycleMeasure e u v) - (cycleMeasure e u v).real univ| ≤
        (2 * (n : ℝ) * |a|) * K := by
  let D := ENNReal.ofReal (2 * R)
  let c (i : Fin n) := (∏ _k ∈ (Finset.univ.erase i).erase (p i), D * box R univ) * (D * D)
  let ρ := (box R).prod (box R)
  let K := ∑ i, (c i).toReal * ∫ z, envelope z ∂ρ
  refine ⟨K, ?_⟩
  intro e he a ha
  let μ (i : Fin n) := pairMeasure e (u i) (v i)
  let (i : Fin n) : IsFiniteMeasure (μ i) := finite_pairMeasure he.1 (hu i).1 (hv i).1
  let ν := Measure.pi μ
  change |(∫ x, evenWeight p a x ∂ν) - ν.real univ| ≤ _
  have hdom (i : Fin n) : ν.map (cross p i) ≤ c i • ρ :=
    cross_dom μ (box R) ENNReal.ofReal_ne_top
      (fun k => (pair_uniform he hR (hu k) (hv k)).1)
      (fun k => (pair_uniform he hR (hu k) (hv k)).2) (hp i)
  have hc (i : Fin n) : c i ≠ ∞ := by
    have hD : D ≠ ∞ := ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top
      (ENNReal.prod_ne_top (fun _ _ => ENNReal.mul_ne_top hD (measure_ne_top _ _)))
      (ENNReal.mul_ne_top hD hD)
  have henv := envelope_integrable (show 0 ≤ R by linarith)
  have henv' (i : Fin n) : Integrable envelope (c i • ρ) := henv.smul_measure (hc i)
  have hi (i : Fin n) : Integrable (fun x => envelope (cross p i x)) ν :=
    ((henv' i).mono_measure (hdom i)).comp_measurable (cross_measurable p i)
  have hbound (i : Fin n) : (∫ x, envelope (cross p i x) ∂ν) ≤
      (c i).toReal * ∫ z, envelope z ∂ρ := by
    rw [← integral_map (cross_measurable p i).aemeasurable envelope_measurable.aestronglyMeasurable,
      ← smul_eq_mul, ← integral_smul_measure]
    exact integral_mono_measure (hdom i) (Eventually.of_forall envelope_nonneg) (henv' i)
  have hme : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} := by
    exact (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have hdiag : ∀ᵐ z : ℝ × ℝ ∂ρ, z.1 ≠ z.2 :=
    (Measure.ae_prod_iff_ae_ae hme).2
      (Eventually.of_forall fun x => ((box R).ae_ne x).mono fun _ h => Ne.symm h)
  have hne : ∀ᵐ x ∂ν, ∀ i, (cross p i x).1 ≠ (cross p i x).2 := by
    rw [ae_all_iff]
    intro i
    exact (ae_map_iff (cross_measurable p i).aemeasurable
      hme).1
      (((Measure.absolutelyContinuous_of_le (hdom i)).trans Measure.smul_absolutelyContinuous).ae_le hdiag)
  let θ := 2 * (n : ℝ) * |a|
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hsum : Integrable (fun x => ∑ i, envelope (cross p i x)) ν :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hpt : ∀ᵐ x ∂ν, ‖evenWeight p a x - 1‖ ≤ θ * ∑ i, envelope (cross p i x) := by
    filter_upwards [hne] with x hx
    rw [Real.norm_eq_abs]
    exact power_product_bound hn (fun i => |(cross p i x).1 - (cross p i x).2|)
      (fun i => abs_pos.mpr (sub_ne_zero.mpr (hx i))) a ha
  have hdiff : Integrable (fun x => evenWeight p a x - 1) ν :=
    (hsum.const_mul θ).mono' ((evenWeight_measurable p a).sub measurable_const).aestronglyMeasurable hpt
  have heven : Integrable (evenWeight p a) ν := by
    refine (hdiff.add (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun x => ?_)
    exact sub_add_cancel _ _
  have hnorm := hdiff.norm
  have hone : (∫ _x : Fin n → ℝ × ℝ, (1 : ℝ) ∂ν) = ν.real univ := by simp
  rw [← hone, ← integral_sub heven (integrable_const 1), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, ‖evenWeight p a x - 1‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, θ * ∑ i, envelope (cross p i x) ∂ν :=
      integral_mono_ae hnorm (hsum.const_mul θ) hpt
    _ = θ * ∑ i, ∫ x, envelope (cross p i x) ∂ν := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ θ * K := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hbound i)) hθ

open OMA.S_mo_173212

private def idx {n : ℕ} (i : Fin n) (j : Fin 2) : Fin (n * 2) :=
  finProdFinEquiv (i, j)

private lemma idx_zero {n : ℕ} (i : Fin n) : (idx i 0).val = 2 * i.val := by
  change 0 + 2 * i.val = _
  exact Nat.zero_add _

private lemma idx_one {n : ℕ} (i : Fin n) : (idx i 1).val = 2 * i.val + 1 := by
  change 1 + 2 * i.val = _
  omega

private def cyclePred {n : ℕ} (i : Fin n) : Fin n :=
  if h : 0 < i.val then ⟨i.val - 1, by have := i.isLt; omega⟩
  else ⟨n - 1, by have := i.isLt; omega⟩

private lemma cyclePred_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : i ≠ cyclePred i := by
  intro hi
  have he := congrArg Fin.val hi
  unfold cyclePred at he
  split at he <;> (simp only at he; omega)

private lemma odd_previous {n : ℕ} (i : Fin n) :
    (2 * i.val + 1 + n * 2 - 1) % (n * 2) = 2 * i.val := by
  rw [show 2 * i.val + 1 + n * 2 - 1 = 2 * i.val + n * 2 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private lemma even_previous {n : ℕ} (i : Fin n) :
    (2 * i.val + n * 2 - 1) % (n * 2) = 2 * (cyclePred i).val + 1 := by
  have hi := i.isLt
  unfold cyclePred
  split
  · rename_i h
    change _ = 2 * (i.val - 1) + 1
    rw [show 2 * i.val + n * 2 - 1 = (2 * (i.val - 1) + 1) + n * 2 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    change _ = 2 * (n - 1) + 1
    rw [show 2 * i.val + n * 2 - 1 = n * 2 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private def pairing (n : ℕ) : (Fin (n * 2) → ℝ) ≃ᵐ (Fin n → ℝ × ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n * 2) => ℝ)
    (finProdFinEquiv : Fin n × Fin 2 ≃ Fin (n * 2))).symm.trans
    (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ)).trans
      (MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.piFinTwo (fun _ => ℝ)))

private lemma pairing_apply {n : ℕ} (x : Fin (n * 2) → ℝ) (i : Fin n) :
    pairing n x i = (x (idx i 0), x (idx i 1)) := rfl

private lemma pairing_symm_fst {n : ℕ} (x : Fin n → ℝ × ℝ) (i : Fin n) :
    (pairing n).symm x (idx i 0) = (x i).1 := by
  have h := congrArg (fun y : Fin n → ℝ × ℝ => (y i).1) ((pairing n).apply_symm_apply x)
  simpa only [pairing_apply] using h

private lemma pairing_symm_snd {n : ℕ} (x : Fin n → ℝ × ℝ) (i : Fin n) :
    (pairing n).symm x (idx i 1) = (x i).2 := by
  have h := congrArg (fun y : Fin n → ℝ × ℝ => (y i).2) ((pairing n).apply_symm_apply x)
  simpa only [pairing_apply] using h

private lemma pair_measPreserving {n : ℕ} (μ : Fin (n * 2) → Measure ℝ)
    [∀ k, IsFiniteMeasure (μ k)] :
    MeasurePreserving (pairing n).symm
      (Measure.pi (fun i : Fin n => (μ (idx i 0)).prod (μ (idx i 1)))) (Measure.pi μ) := by
  refine ⟨(pairing n).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (pairing n).symm.measurable (MeasurableSet.univ_pi hs)]
  have he :
      (pairing n).symm ⁻¹' univ.pi s =
        univ.pi (fun i => (s (idx i 0)) ×ˢ (s (idx i 1))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h i
      rw [← pairing_symm_fst x i, ← pairing_symm_snd x i]
      exact ⟨h (idx i 0), h (idx i 1)⟩
    · intro h j
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      change (pairing n).symm x (idx i k) ∈ s (idx i k)
      have hk : k.val = 0 ∨ k.val = 1 := by
        have := k.isLt
        omega
      rcases hk with h₀ | h₁
      · have hk₀ : k = 0 := Fin.eq_of_val_eq h₀
        rw [hk₀, pairing_symm_fst]
        exact (h i).1
      · have hk₁ : k = 1 := Fin.eq_of_val_eq h₁
        rw [hk₁, pairing_symm_snd]
        exact (h i).2
  rw [he, Measure.pi_pi]
  simp only [Measure.prod_prod]
  rw [Fintype.prod_equiv finProdFinEquiv.symm (fun j => μ j (s j))
    (fun k => μ (idx k.1 k.2) (s (idx k.1 k.2))) (fun j => by
      simp only [idx, Prod.mk.eta, Equiv.apply_symm_apply]), Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two]

private lemma prod_range_pairs {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    (∏ j ∈ Finset.range (n * 2), g j) = ∏ i : Fin n, g (2 * i.val) * g (2 * i.val + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, Fin.prod_univ_castSucc, ih]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_comm n 2, mul_assoc]

private lemma integrand_pairing {n : ℕ} (a e : ℝ) (x : Fin n → ℝ × ℝ) :
    e ^ n * integrand (n * 2) a (e - 1) ((pairing n).symm x) =
      (∏ i, kernel e (x i).1 (x i).2) * evenWeight cyclePred a x := by
  unfold integrand
  rw [prod_range_pairs]
  have hc0 (i : Fin n) :
      coord ((pairing n).symm x) (2 * i.val) = (x i).1 := by
    rw [← idx_zero, coord, dif_pos (idx i 0).isLt, pairing_symm_fst]
  have hc1 (i : Fin n) :
      coord ((pairing n).symm x) (2 * i.val + 1) = (x i).2 := by
    rw [← idx_one, coord, dif_pos (idx i 1).isLt, pairing_symm_snd]
  simp only [even_previous, odd_previous, hc0, hc1, show ∀ k : ℕ, (2 * k) % 2 = 0 by omega,
    show ∀ k : ℕ, (2 * k + 1) % 2 = 1 by omega, if_true, Nat.one_ne_zero, if_false]
  rw [Finset.prod_mul_distrib]
  unfold evenWeight cross kernel
  simp_rw [abs_sub_comm (x _).2 (x _).1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma cycle_integral_eq {n : ℕ} (t : Fin (n * 2) → ℝ)
    (ht : ∀ i, 0 ≤ t i) {R : ℝ} (hR : 0 ≤ R) (hRt : ∀ i, t i ≤ R)
    {e : ℝ} (he : 0 < e) (a : ℝ) :
    e ^ n * f (n * 2) a (e - 1) t =
      ∫ x, evenWeight cyclePred a x ∂cycleMeasure e
        (fun i => t (idx i 0)) (fun i => t (idx i 1)) := by
  let μ (i : Fin (n * 2)) := box (t i)
  let μpair (i : Fin n) := (μ (idx i 0)).prod (μ (idx i 1))
  let w (_ : Fin n) (z : ℝ × ℝ) := kernel e z.1 z.2
  have hμ : (volume : Measure (Fin (n * 2) → ℝ)).restrict
      (univ.pi (fun i => Icc 0 (t i))) = Measure.pi μ := by
    exact Measure.restrict_pi_pi (fun _ : Fin (n * 2) => (volume : Measure ℝ)) _
  let (i : Fin n) : IsFiniteMeasure ((μpair i).withDensity (fun z => ENNReal.ofReal (w i z))) :=
    finite_pairMeasure he (ht (idx i 0)) (ht (idx i 1))
  have hdensity : cycleMeasure e (fun i => t (idx i 0)) (fun i => t (idx i 1)) =
      (Measure.pi μpair).withDensity (fun x => ENNReal.ofReal (∏ i, w i (x i))) :=
    pi_density μpair w (fun _ z => kernel_nonneg he.le z.1 z.2)
      (fun i => kernel_integrable_rect he hR (hRt (idx i 0)) (hRt (idx i 1)))
  have hmeas : Measurable (fun x : Fin n → ℝ × ℝ => ENNReal.ofReal (∏ i, w i (x i))) :=
    (Finset.measurable_prod _ fun i _ => (kernel_measurable e).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [f, hμ, ← integral_const_mul, ← (pair_measPreserving μ).integral_comp',
    hdensity, integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [w]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg (fun _ _ => kernel_nonneg he.le _ _)), smul_eq_mul]
  exact integrand_pairing a e x

private lemma cycleMeasure_limit {n : ℕ} {R : ℝ} (hR : 1 ≤ R) (u v : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Icc 0 R) (hv : ∀ i, v i ∈ Icc 0 R) :
    Tendsto (fun e => (cycleMeasure e u v).real univ) (𝓝[Ioi 0] 0)
      (𝓝 (∏ i, (u i + v i - |v i - u i|))) := by
  refine (tendsto_finsetProd Finset.univ (fun i _ => pairMeasure_limit hR (hu i) (hv i))).congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[Ioi 0] 0, e ∈ Ioi 0)] with e he
  let (i : Fin n) : IsFiniteMeasure (pairMeasure e (u i) (v i)) :=
    finite_pairMeasure he (hu i).1 (hv i).1
  simp only [cycleMeasure, measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]

private theorem main_mul (n : ℕ) (hn : 2 ≤ n) (t : Fin (n * 2) → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun p : ℝ × ℝ => (p.2 + 1) ^ n * f (n * 2) p.1 p.2 t)
      (𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))) (𝓝 (C t)) := by
  let R := max 1 (∑ i, t i)
  have hR : 1 ≤ R := le_max_left _ _
  have hRt (i : Fin (n * 2)) : t i ≤ R :=
    (Finset.single_le_sum (fun j _ => (ht j).le) (Finset.mem_univ i)).trans (le_max_right _ _)
  let u (i : Fin n) := t (idx i 0)
  let v (i : Fin n) := t (idx i 1)
  have hu (i : Fin n) : u i ∈ Icc 0 R := ⟨(ht _).le, hRt _⟩
  have hv (i : Fin n) : v i ∈ Icc 0 R := ⟨(ht _).le, hRt _⟩
  let L := 𝓝[{p : ℝ × ℝ | -1 < p.2}] ((0 : ℝ), (-1 : ℝ))
  let e (p : ℝ × ℝ) := p.2 + 1
  have he0 : Tendsto e L (𝓝 0) := by
    have hc : Continuous e := by dsimp [e]; fun_prop
    simpa [e] using (hc.tendsto ((0 : ℝ), (-1 : ℝ))).mono_left
      (nhdsWithin_le_nhds (s := {p : ℝ × ℝ | -1 < p.2}))
  have hePos : ∀ᶠ p in L, 0 < e p := by
    filter_upwards [(self_mem_nhdsWithin :
      ∀ᶠ p : ℝ × ℝ in L, p ∈ {p : ℝ × ℝ | -1 < p.2})] with p hp
    change -1 < p.2 at hp
    dsimp [e]
    linarith
  have heWithin : Tendsto e L (𝓝[Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨he0, hePos⟩
  have ha0 : Tendsto (fun p : ℝ × ℝ => p.1) L (𝓝 0) :=
    (continuous_fst.tendsto ((0 : ℝ), (-1 : ℝ))).mono_left nhdsWithin_le_nhds
  have hC : (∏ i, (u i + v i - |v i - u i|)) = C t := by
    unfold C
    rw [show n * 2 / 2 = n by omega, ← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro i _
    change t (idx i 0) + t (idx i 1) - |t (idx i 1) - t (idx i 0)| =
      coord t (2 * i.val + 1) + coord t (2 * i.val) -
        |coord t (2 * i.val + 1) - coord t (2 * i.val)|
    rw [← idx_one i, ← idx_zero i]
    simp only [coord, dif_pos (idx i 0).isLt, dif_pos (idx i 1).isLt, add_comm]
  have hmass := (cycleMeasure_limit hR u v hu hv).comp heWithin
  rw [hC] at hmass
  obtain ⟨K, hK⟩ := evenWeight_error (show 0 < n by omega) cyclePred
    (cyclePred_ne hn) hR u v hu hv
  have haθ : Tendsto (fun p : ℝ × ℝ => 2 * (n : ℝ) * |p.1|) L (𝓝 0) := by
    simpa using ha0.abs.const_mul (2 * (n : ℝ))
  let F (p : ℝ × ℝ) := ∫ x, evenWeight cyclePred p.1 x ∂cycleMeasure (e p) u v
  let M (p : ℝ × ℝ) := (cycleMeasure (e p) u v).real univ
  have hdiff : Tendsto (fun p => F p - M p) L (𝓝 0) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simp only [sub_zero, Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using haθ.mul_const K) (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hePos, he0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      haθ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with p hp hp' hp''
    exact hK (e p) ⟨hp, hp'⟩ p.1 hp''
  have hF : Tendsto F L (𝓝 (C t)) := by
    simpa only [zero_add, sub_add_cancel] using hdiff.add (show Tendsto M L (𝓝 (C t)) from hmass)
  refine hF.congr' ?_
  filter_upwards [hePos] with p hp
  have h := cycle_integral_eq t (fun i => (ht i).le) (by linarith) hRt hp p.1
  simpa only [F, u, v, e, add_sub_cancel_right] using h.symm

end OMA.Mo173212

theorem OMA.solution : type_of% @OMA.S_mo_173212.main := by
  intro m hm hmEven
  obtain ⟨n, hn⟩ := hmEven
  rw [← Nat.two_mul, Nat.mul_comm 2 n] at hn
  subst m
  rw [show n * 2 / 2 = n by omega]
  exact OMA.Mo173212.main_mul n (by omega)
