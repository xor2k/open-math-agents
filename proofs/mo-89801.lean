import OMAStatements.S_mo_89801
import Mathlib

namespace OMA.P_mo_89801

open Set Filter Function MeasureTheory OMA.S_mo_89801
open scoped Topology ContDiff ENNReal

instance hk_inst_haar (d : ℕ) : (volume : Measure (SpaceTime d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

lemma hk_chi_meas : Measurable (fun p : ℝ × ℝ => chi p.1 p.2) := by
  unfold chi
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  · exact (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)

lemma hk_chi_abs_le (ξ v : ℝ) : |chi ξ v| ≤ 1 := by
  unfold chi; split_ifs <;> norm_num

lemma hk_chi_sq (v : ℝ) : (fun ξ => chi ξ v ^ 2) = (uIcc 0 v).indicator 1 := by
  funext ξ
  unfold chi
  simp only [Set.indicator, Set.mem_uIcc, Pi.one_apply]
  split_ifs <;> first | (norm_num; done) | (exfalso; tauto)

lemma hk_integral_chi_sq (v : ℝ) : ∫ ξ, chi ξ v ^ 2 = |v| := by
  rw [hk_chi_sq, integral_indicator_one measurableSet_uIcc, Real.volume_real_interval]
  simp

lemma hk_integrable_chi_sq (v : ℝ) : Integrable (fun ξ => chi ξ v ^ 2) := by
  rw [hk_chi_sq]
  exact (integrable_indicator_iff measurableSet_uIcc).2 (integrableOn_const (by simp) (by simp))

lemma hk_chi_eq_of_not_mem (ξ a b : ℝ) (h : ξ ∉ uIcc a b) : chi ξ a = chi ξ b := by
  rw [Set.mem_uIcc] at h
  push Not at h
  unfold chi
  split_ifs <;> first | rfl | (exfalso; grind)

lemma hk_chi_sub_le (ξ a b : ℝ) :
    ‖chi ξ a - chi ξ b‖ₑ ≤ 2 * (uIcc a b).indicator 1 ξ := by
  by_cases h : ξ ∈ uIcc a b
  · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
    have : ‖chi ξ a - chi ξ b‖ ≤ 2 := by
      have h1 := hk_chi_abs_le ξ a
      have h2 := hk_chi_abs_le ξ b
      rw [abs_le] at h1 h2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    calc ‖chi ξ a - chi ξ b‖ₑ = ENNReal.ofReal ‖chi ξ a - chi ξ b‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
      _ = 2 := by simp
  · rw [hk_chi_eq_of_not_mem ξ a b h]; simp

lemma hk_lint_chi_sub (a b : ℝ) : ∫⁻ ξ, ‖chi ξ a - chi ξ b‖ₑ ≤ 2 * ‖a - b‖ₑ := by
  calc ∫⁻ ξ, ‖chi ξ a - chi ξ b‖ₑ ≤ ∫⁻ ξ, 2 * (uIcc a b).indicator 1 ξ :=
        lintegral_mono fun ξ => hk_chi_sub_le ξ a b
    _ = 2 * volume (uIcc a b) := by
        rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_uIcc),
          lintegral_indicator_one measurableSet_uIcc]
    _ = 2 * ‖a - b‖ₑ := by
        rw [Real.volume_interval, Real.enorm_eq_ofReal_abs, abs_sub_comm]

lemma hk_pointwise {d : ℕ} (ρ g : SpaceTime d → ℝ) (hρm : Measurable ρ)
    (hρi : Integrable ρ) (hnn : ∀ w, 0 ≤ ρ w) (h1 : ∫ w, ρ w = 1) (hg : Measurable g)
    (z : SpaceTime d) :
    ‖(∫ ξ, (smoothChi ρ g z ξ) ^ 2) - |g z|‖ₑ ≤
      4 * ∫⁻ w, ENNReal.ofReal (ρ w) * ‖g (z - w) - g z‖ₑ := by
  set B := ∫⁻ w, ENNReal.ofReal (ρ w) * ‖g (z - w) - g z‖ₑ with hB
  by_cases hBt : B = ⊤
  · rw [hBt, ENNReal.mul_top (by norm_num)]; exact le_top
  set S := smoothChi ρ g z with hS
  set C : ℝ → ℝ := fun ξ => chi ξ (g z) with hC
  have hgz : Measurable (fun w : SpaceTime d => g (z - w)) :=
    hg.comp (measurable_const.sub measurable_id)
  have hjoint : Measurable (fun p : ℝ × SpaceTime d => chi p.1 (g (z - p.2))) :=
    hk_chi_meas.comp (measurable_fst.prodMk (hgz.comp measurable_snd))
  have hjoint2 : Measurable (fun p : ℝ × SpaceTime d => chi p.1 (g z)) :=
    hk_chi_meas.comp (measurable_fst.prodMk measurable_const)
  have hn1 : ∀ ξ v, ‖chi ξ v‖ ≤ 1 := fun ξ v => by
    rw [Real.norm_eq_abs]; exact hk_chi_abs_le ξ v
  have hint : ∀ ξ (h : SpaceTime d → ℝ), Measurable h →
      Integrable (fun w => ρ w * chi ξ (h w)) := by
    intro ξ h hh
    refine hρi.mono' ?_ (Eventually.of_forall fun w => ?_)
    · exact (hρm.mul (hk_chi_meas.comp (measurable_const.prodMk hh))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (hnn w)]
      exact mul_le_of_le_one_right (hnn w) (hn1 _ _)
  have hSle : ∀ ξ, ‖S ξ‖ ≤ 1 := by
    intro ξ
    have := norm_integral_le_of_norm_le hρi (Eventually.of_forall fun w => (by
      rw [norm_mul, Real.norm_of_nonneg (hnn w)]
      exact mul_le_of_le_one_right (hnn w) (hn1 ξ (g (z - w))) :
        ‖ρ w * chi ξ (g (z - w))‖ ≤ ρ w))
    rw [h1] at this
    exact this
  -- D ξ
  set D : ℝ → ℝ≥0∞ := fun ξ =>
    ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (g (z - w)) - chi ξ (g z)‖ₑ with hD
  have hSC : ∀ ξ, ‖S ξ - C ξ‖ₑ ≤ D ξ := by
    intro ξ
    have heq : S ξ - C ξ = ∫ w, (ρ w * chi ξ (g (z - w)) - ρ w * chi ξ (g z)) := by
      rw [integral_sub (hint ξ _ hgz) (hint ξ _ measurable_const), integral_mul_const, h1,
        one_mul]
      rfl
    rw [heq]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun w => ?_))
    rw [← mul_sub, enorm_mul, Real.enorm_eq_ofReal (hnn w)]
  have hsq : ∀ ξ, ‖S ξ ^ 2 - C ξ ^ 2‖ₑ ≤ 2 * D ξ := by
    intro ξ
    refine le_trans ?_ (mul_le_mul_right (hSC ξ) 2)
    have h2 : S ξ ^ 2 - C ξ ^ 2 = (S ξ + C ξ) * (S ξ - C ξ) := by ring
    rw [h2, enorm_mul]
    gcongr
    rw [Real.enorm_eq_ofReal_abs]
    have : |S ξ + C ξ| ≤ 2 := by
      have a := hSle ξ
      have b := hn1 ξ (g z)
      rw [Real.norm_eq_abs] at a b
      calc |S ξ + C ξ| ≤ |S ξ| + |C ξ| := abs_add_le _ _
        _ ≤ 2 := by linarith
    calc ENNReal.ofReal |S ξ + C ξ| ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
      _ = 2 := by norm_num
  have hDint : ∫⁻ ξ, D ξ ≤ 2 * B := by
    simp only [hD]
    rw [lintegral_lintegral_swap]
    · calc ∫⁻ w, ∫⁻ ξ, ENNReal.ofReal (ρ w) * ‖chi ξ (g (z - w)) - chi ξ (g z)‖ₑ
          = ∫⁻ w, ENNReal.ofReal (ρ w) * ∫⁻ ξ, ‖chi ξ (g (z - w)) - chi ξ (g z)‖ₑ := by
            refine lintegral_congr fun w => ?_
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ∫⁻ w, ENNReal.ofReal (ρ w) * (2 * ‖g (z - w) - g z‖ₑ) :=
            lintegral_mono fun w => mul_le_mul_right (hk_lint_chi_sub _ _) _
        _ = 2 * B := by
            rw [hB, ← lintegral_const_mul' _ _ (by norm_num)]
            refine lintegral_congr fun w => ?_
            ring
    · refine Measurable.aemeasurable ?_
      refine (hρm.comp measurable_snd).ennreal_ofReal.mul ?_
      exact (hjoint.sub hjoint2).enorm
  have hSm : StronglyMeasurable S := by
    have : StronglyMeasurable (fun p : ℝ × SpaceTime d => ρ p.2 * chi p.1 (g (z - p.2))) :=
      ((hρm.comp measurable_snd).mul hjoint).stronglyMeasurable
    exact this.integral_prod_right'
  have hCm : Measurable C := hk_chi_meas.comp (measurable_id.prodMk measurable_const)
  have hfin : ∫⁻ ξ, ‖S ξ ^ 2 - C ξ ^ 2‖ₑ ≤ 4 * B := by
    calc ∫⁻ ξ, ‖S ξ ^ 2 - C ξ ^ 2‖ₑ ≤ ∫⁻ ξ, 2 * D ξ := lintegral_mono hsq
      _ ≤ 2 * (2 * B) := by
          rw [lintegral_const_mul' _ _ (by norm_num)]
          exact mul_le_mul_right hDint 2
      _ = 4 * B := by rw [← mul_assoc]; norm_num
  have hI : Integrable (fun ξ => S ξ ^ 2 - C ξ ^ 2) := by
    refine ⟨((hSm.pow 2).sub (hCm.stronglyMeasurable.pow 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hfin (ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.2 hBt))
  have hS2 : Integrable (fun ξ => S ξ ^ 2) := by
    have := hI.add (hk_integrable_chi_sq (g z))
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    simp [hC]
  have : (∫ ξ, S ξ ^ 2) - |g z| = ∫ ξ, (S ξ ^ 2 - C ξ ^ 2) := by
    rw [integral_sub hS2 (hk_integrable_chi_sq (g z)), hk_integral_chi_sq]
  rw [this]
  exact (enorm_integral_le_lintegral_enorm _).trans hfin

lemma hk_transl {d : ℕ} (g : SpaceTime d → ℝ) (hg : Measurable g) (K K' : Set (SpaceTime d))
    (hK : IsCompact K) (hK'm : MeasurableSet K') (r0 : ℝ) (hr0 : 0 < r0)
    (hmem : ∀ z ∈ K, ∀ w : SpaceTime d, ‖w‖ ≤ r0 → z - w ∈ K')
    (hgi : IntegrableOn g K') (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ r > 0, ∀ w : SpaceTime d, ‖w‖ < r → ∫⁻ z in K, ‖g (z - w) - g z‖ₑ ≤ δ := by
  by_cases htop : δ = ⊤
  · exact ⟨1, one_pos, fun w _ => htop ▸ le_top⟩
  have : (volume : Measure (SpaceTime d)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant
  have : (volume : Measure (SpaceTime d)).IsAddRightInvariant :=
    IsAddLeftInvariant.isAddRightInvariant
  set h := K'.indicator g with hh
  have hhi : Integrable h := (integrable_indicator_iff hK'm).2 hgi
  have hhm : Measurable h := hg.indicator hK'm
  have hη : δ / 3 ≠ 0 := (ENNReal.div_pos hδ.ne' (by norm_num)).ne'
  obtain ⟨c, hcs, hcl, hcc, -⟩ := hhi.exists_hasCompactSupport_lintegral_sub_le hη
  have hcm : Measurable c := hcc.measurable
  have huc := hcs.uniformContinuous_of_continuous hcc
  obtain ⟨n, hnpos, hn⟩ := ENNReal.exists_nnreal_pos_mul_lt (hK.measure_lt_top (μ := volume)).ne hη
  obtain ⟨r, hrpos, hr⟩ := Metric.uniformContinuous_iff.1 huc (n : ℝ) (by exact_mod_cast hnpos)
  refine ⟨min r0 r, lt_min hr0 hrpos, fun w hw => ?_⟩
  have hw0 : ‖w‖ ≤ r0 := (lt_of_lt_of_le hw (min_le_left _ _)).le
  have hwr : ‖w‖ < r := lt_of_lt_of_le hw (min_le_right _ _)
  have hK0 : ∀ z ∈ K, z ∈ K' := fun z hz => by simpa using hmem z hz 0 (by simp [hr0.le])
  calc ∫⁻ z in K, ‖g (z - w) - g z‖ₑ
      = ∫⁻ z in K, ‖h (z - w) - h z‖ₑ := by
        refine setLIntegral_congr_fun hK.measurableSet (fun z hz => ?_)
        simp only [hh, indicator_of_mem (hmem z hz w hw0), indicator_of_mem (hK0 z hz)]
    _ ≤ ∫⁻ z in K, (‖h (z - w) - c (z - w)‖ₑ + ‖c (z - w) - c z‖ₑ + ‖c z - h z‖ₑ) := by
        refine lintegral_mono (fun z => ?_)
        calc ‖h (z - w) - h z‖ₑ
            = ‖(h (z - w) - c (z - w)) + (c (z - w) - c z) + (c z - h z)‖ₑ := by
              congr 1; ring
          _ ≤ _ := (enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _)
    _ = (∫⁻ z in K, ‖h (z - w) - c (z - w)‖ₑ) + (∫⁻ z in K, ‖c (z - w) - c z‖ₑ)
          + (∫⁻ z in K, ‖c z - h z‖ₑ) := by
        rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ δ / 3 + δ / 3 + δ / 3 := by
        gcongr
        · calc ∫⁻ z in K, ‖h (z - w) - c (z - w)‖ₑ
              ≤ ∫⁻ z, ‖h (z - w) - c (z - w)‖ₑ := setLIntegral_le_lintegral _ _
            _ = ∫⁻ z, ‖h z - c z‖ₑ := lintegral_sub_right_eq_self (fun x => ‖h x - c x‖ₑ) w
            _ ≤ δ / 3 := hcl
        · calc ∫⁻ z in K, ‖c (z - w) - c z‖ₑ ≤ ∫⁻ z in K, (n : ℝ≥0∞) := by
                refine lintegral_mono (fun z => ?_)
                have := hr (a := z - w) (b := z) (by simpa [dist_eq_norm] using hwr)
                rw [dist_eq_norm] at this
                rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal this.le
            _ = n * volume K := by rw [setLIntegral_const]
            _ ≤ δ / 3 := hn.le
        · calc ∫⁻ z in K, ‖c z - h z‖ₑ ≤ ∫⁻ z, ‖c z - h z‖ₑ := setLIntegral_le_lintegral _ _
            _ = ∫⁻ z, ‖h z - c z‖ₑ := by simp_rw [enorm_sub_rev]
            _ ≤ δ / 3 := hcl
    _ = δ := ENNReal.add_thirds δ

lemma hk_tonelli {d : ℕ} (ρ g : SpaceTime d → ℝ) (hρm : Measurable ρ) (hg : Measurable g)
    (K : Set (SpaceTime d)) :
    ∫⁻ z in K, ∫⁻ w, ENNReal.ofReal (ρ w) * ‖g (z - w) - g z‖ₑ =
      ∫⁻ w, ENNReal.ofReal (ρ w) * ∫⁻ z in K, ‖g (z - w) - g z‖ₑ := by
  rw [lintegral_lintegral_swap]
  · congr 1; funext w
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · apply Measurable.aemeasurable
    exact (hρm.comp measurable_snd).ennreal_ofReal.mul
      (((hg.comp (measurable_fst.sub measurable_snd)).sub (hg.comp measurable_fst)).enorm)

lemma hk_measurable_version {d : ℕ} (u : SpaceTime d → ℝ) (K' : Set (SpaceTime d))
    (hu : IntegrableOn u K') :
    ∃ g : SpaceTime d → ℝ, Measurable g ∧ IntegrableOn g K' ∧ ∀ᵐ y, y ∈ K' → u y = g y := by
  refine ⟨hu.aestronglyMeasurable.mk u, hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    hu.congr hu.aestronglyMeasurable.ae_eq_mk, ?_⟩
  exact ae_imp_of_ae_restrict hu.aestronglyMeasurable.ae_eq_mk

lemma hk_ae_translate {d : ℕ} (u g : SpaceTime d → ℝ) (K' : Set (SpaceTime d))
    (h : ∀ᵐ y, y ∈ K' → u y = g y) (z : SpaceTime d) :
    ∀ᵐ w, z - w ∈ K' → u (z - w) = g (z - w) := by
  have hq : Measure.QuasiMeasurePreserving (fun w : SpaceTime d => z - w) volume volume :=
    quasiMeasurePreserving_sub_left_of_right_invariant volume z
  exact hq.ae h

lemma hk_smoothChi_congr {d : ℕ} (ρ u g : SpaceTime d → ℝ) (z : SpaceTime d)
    (h : ∀ᵐ w, w ∈ support ρ → u (z - w) = g (z - w)) :
    smoothChi ρ u z = smoothChi ρ g z := by
  funext ξ
  unfold smoothChi
  apply integral_congr_ae
  filter_upwards [h] with w hw
  by_cases hs : w ∈ support ρ
  · rw [hw hs]
  · rw [Function.notMem_support.1 hs]; simp

lemma hk_future_open (d : ℕ) : IsOpen (future d) :=
  isOpen_lt continuous_const continuous_fst

lemma key : type_of% @OMA.S_mo_89801.main := by
  intro d u A hu _ _ ρ hρ hsupp K hK hKf
  obtain ⟨r0, hr0, hth⟩ := hK.exists_cthickening_subset_open (hk_future_open d) hKf
  have hK'c : IsCompact (Metric.cthickening r0 K) := hK.cthickening
  obtain ⟨g, hgm, hgi, hug⟩ := hk_measurable_version u _ (hu _ hK'c hth)
  have hmem : ∀ z ∈ K, ∀ w : SpaceTime d, ‖w‖ ≤ r0 → z - w ∈ Metric.cthickening r0 K := by
    intro z hz w hw
    apply Metric.mem_cthickening_of_dist_le _ z _ _ hz
    simpa [dist_eq_norm] using hw
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ4 : 0 < δ / 4 := ENNReal.div_pos_iff.2 ⟨hδ.ne', by norm_num⟩
  obtain ⟨r1, hr1, htr⟩ := hk_transl g hgm K _ hK Metric.isClosed_cthickening.measurableSet r0 hr0 hmem hgi (δ / 4) hδ4
  filter_upwards [self_mem_nhdsWithin, hsupp (min r0 r1) (lt_min hr0 hr1)] with ε hε hs
  obtain ⟨hcd, hcs, hnn, hint⟩ := hρ ε hε
  have hρi : Integrable (ρ ε) := hcd.continuous.integrable_of_hasCompactSupport hcs
  have hρm : Measurable (ρ ε) := hcd.continuous.measurable
  have hsm : ∀ w ∈ support (ρ ε), ‖w‖ < r0 ∧ ‖w‖ < r1 := by
    intro w hw
    have := hs hw
    rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at this
    exact this
  calc ∫⁻ z in K, ‖(∫ ξ, (smoothChi (ρ ε) u z ξ) ^ 2) - |u z|‖ₑ
      = ∫⁻ z in K, ‖(∫ ξ, (smoothChi (ρ ε) g z ξ) ^ 2) - |g z|‖ₑ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hug] with z hz h
        have hc : smoothChi (ρ ε) u z = smoothChi (ρ ε) g z := by
          apply hk_smoothChi_congr
          filter_upwards [hk_ae_translate u g _ hug z] with w hw hws
          exact hw (hmem z hz w (hsm w hws).1.le)
        rw [hc, h (Metric.self_subset_cthickening K hz)]
    _ ≤ ∫⁻ z in K, 4 * ∫⁻ w, ENNReal.ofReal (ρ ε w) * ‖g (z - w) - g z‖ₑ :=
        lintegral_mono fun z => hk_pointwise (ρ ε) g hρm hρi hnn hint hgm z
    _ = 4 * ∫⁻ w, ENNReal.ofReal (ρ ε w) * ∫⁻ z in K, ‖g (z - w) - g z‖ₑ := by
        rw [lintegral_const_mul' _ _ (by norm_num), hk_tonelli (ρ ε) g hρm hgm K]
    _ ≤ 4 * ∫⁻ w, ENNReal.ofReal (ρ ε w) * (δ / 4) := by
        refine mul_le_mul_right (lintegral_mono fun w => ?_) 4
        by_cases hw : ρ ε w = 0
        · simp [hw]
        · exact mul_le_mul_right (htr w (hsm w hw).2) _
    _ = 4 * (δ / 4) := by
        rw [lintegral_mul_const _ hρm.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall hnn), hint,
          ENNReal.ofReal_one, one_mul]
    _ ≤ δ := ENNReal.mul_div_le

end OMA.P_mo_89801

theorem OMA.solution : type_of% @OMA.S_mo_89801.main := OMA.P_mo_89801.key
