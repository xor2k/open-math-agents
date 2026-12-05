import OMAStatements.S_mo_171704
open OMA.S_mo_171704
open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

lemma mo171704_bump_subset {a b r : ℝ} (hr : 0 < r) (hr' : r < (b-a)/2) :
    tsupport (↑(⟨r/2, r, by linarith, by linarith⟩ :
      ContDiffBump ((a+b)/2)) : ℝ → ℝ) ⊆ Ioo a b := by
  rw [ContDiffBump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma mo171704_local {a b : ℝ} {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b))
    (ht : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b → ∫ x in Ioo a b, ψ x * w x = 0) :
    w =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have H (r : ℚ) : ∀ᵐ x ∂volume.restrict (Ioo a b),
      0 < (r : ℝ) → (r : ℝ) < (b-a)/2 →
      dist x ((a+b)/2) < r → w x = 0 := by
    by_cases hr : 0 < (r : ℝ) ∧ (r : ℝ) < (b-a)/2
    · let χ : ContDiffBump ((a+b)/2) := ⟨r/2, r, by linarith [hr.1], by linarith [hr.1]⟩
      have hi : Integrable (fun x => χ x * w x) (volume.restrict (Ioo a b)) :=
        hw.bdd_mul (c := 1) χ.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
            exact χ.le_one)
      have hz : ∀ᵐ x ∂volume.restrict (Ioo a b), χ x * w x = 0 := by
        apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
        intro ψ hψ hψc
        have h := ht (fun x => ψ x * χ x) (hψ.mul χ.contDiff)
          (χ.hasCompactSupport.mul_left)
          (tsupport_mul_subset_right.trans (mo171704_bump_subset hr.1 hr.2))
        simpa only [smul_eq_mul, mul_assoc] using h
      filter_upwards [hz] with x hx _ _ hd
      exact (mul_eq_zero.mp hx).resolve_left (ne_of_gt (χ.pos_of_mem_ball hd))
    · exact Eventually.of_forall fun x h₁ h₂ _ => (hr ⟨h₁,h₂⟩).elim
  filter_upwards [ae_all_iff.mpr H, ae_restrict_mem measurableSet_Ioo] with x hx hxab
  have hdist : dist x ((a+b)/2) < (b-a)/2 := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hxab.1], by linarith [hxab.2]⟩
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hdist
  exact hx r (lt_of_le_of_lt dist_nonneg hr) hr' hr

lemma mo171704_test_primitive {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Ioo a b) (hi : ∫ x, g x = 0) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      tsupport G ⊆ Ioo a b ∧ deriv G = g := by
  by_cases hn : (tsupport g).Nonempty
  · obtain ⟨c, hcl, hcm⟩ := hc.isCompact.exists_isLeast hn
    obtain ⟨d, hdl, hdm⟩ := hc.isCompact.exists_isGreatest hn
    have hac := (hs hcl).1
    have hdb := (hs hdl).2
    let G (x : ℝ) := ∫ t in a..x, g t
    have hD (x : ℝ) : HasDerivAt G (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable a x)
        hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
    have he : deriv G = g := funext fun x => (hD x).deriv
    have hsup : Function.support G ⊆ Icc c d := by
      intro x hx
      by_contra hn
      apply hx
      rcases not_and_or.mp (show ¬ (c ≤ x ∧ x ≤ d) from hn) with hl | hr
      · change (∫ t in a..x, g t) = 0
        rw [intervalIntegral.integral_congr (g := fun _ => 0) ?_, intervalIntegral.integral_zero]
        intro y hy
        apply image_eq_zero_of_notMem_tsupport
        intro hyt
        have hle := hcm hyt
        rw [uIcc] at hy
        have := hy.2
        change y ≤ max a x at this
        rcases le_max_iff.mp this with h | h <;> linarith [not_le.mp hl]
      · change (∫ t in a..x, g t) = 0
        rw [intervalIntegral.integral_of_le (by linarith [hcm hdl, not_le.mp hr] : a ≤ x),
          setIntegral_eq_integral_of_forall_compl_eq_zero, hi]
        intro y hy
        apply image_eq_zero_of_notMem_tsupport
        intro hyt
        exact hy ⟨lt_of_lt_of_le hac (hcm hyt), (hdm hyt).trans (not_le.mp hr).le⟩
    refine ⟨G, contDiff_infty_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, he ▸ hg⟩,
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup, ?_, he⟩
    exact (closure_minimal hsup isClosed_Icc).trans fun x hx =>
      ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  · have he : g = 0 := funext fun x =>
      image_eq_zero_of_notMem_tsupport fun hx => hn ⟨x, hx⟩
    subst g
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by funext x; simp⟩

lemma mo171704_mul_integrable {a b : ℝ} {w ψ : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b)) (hψ : Continuous ψ) :
    IntegrableOn (fun x => ψ x * w x) (Ioo a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := ψ) hψ.continuousOn
  exact hw.bdd_mul hψ.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hC x (Ioo_subset_Icc_self hx))

lemma mo171704_const {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b))
    (ht : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b → ∫ x in Ioo a b, w x * deriv ψ x = 0) :
    ∃ C : ℝ, w =ᵐ[volume.restrict (Ioo a b)] fun _ => C := by
  let r := (b-a)/4
  have hr : 0 < r := by dsimp [r]; linarith
  let η : ContDiffBump ((a+b)/2) := ⟨r/2, r, by linarith, by linarith⟩
  have hηs : tsupport (η : ℝ → ℝ) ⊆ Ioo a b :=
    mo171704_bump_subset hr (by dsimp [r]; linarith)
  have hp : (∫ x, η x) ≠ 0 := ne_of_gt η.integral_pos
  let C := (∫ x in Ioo a b, η x * w x) / (∫ x, η x)
  refine ⟨C, ?_⟩
  have hwC : IntegrableOn (fun x => w x - C) (Ioo a b) :=
    hw.sub ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      ((continuous_const.intervalIntegrable a b)))
  have hz := mo171704_local hwC (fun ψ hψ hψc hψs => by
    let k := (∫ x, ψ x) / (∫ x, η x)
    let g (x : ℝ) := ψ x - k * η x
    have hkg : ContDiff ℝ ∞ (fun x => k * η x) := contDiff_const.mul η.contDiff
    have hkc : HasCompactSupport (fun x => k * η x) := η.hasCompactSupport.mul_left
    have hg : ContDiff ℝ ∞ g := hψ.sub hkg
    have hgc : HasCompactSupport g := hψc.sub hkc
    have hgs : tsupport g ⊆ Ioo a b :=
      (tsupport_sub _ _).trans (union_subset hψs (tsupport_mul_subset_right.trans hηs))
    have hgi : ∫ x, g x = 0 := by
      rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψc)
        (hkg.continuous.integrable_of_hasCompactSupport hkc), integral_const_mul]
      dsimp [k]
      field_simp
      ring
    obtain ⟨G, hG, hGc, hGs, he⟩ := mo171704_test_primitive hg hgc hgs hgi
    have htG := ht G hG hGc hGs
    rw [he] at htG
    have hψw := mo171704_mul_integrable hw hψ.continuous
    have hηw := mo171704_mul_integrable hw η.continuous
    have hψC := mo171704_mul_integrable (w := fun _ => C)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp (continuous_const.intervalIntegrable a b))
      hψ.continuous
    have hcalc : (∫ x in Ioo a b, ψ x * w x) -
        k * (∫ x in Ioo a b, η x * w x) = 0 := by
      rw [← integral_const_mul k, ← integral_sub hψw (hηw.const_mul k), ← htG]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by dsimp [g]; ring
    simp only [mul_sub]
    rw [integral_sub hψw hψC, integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hm => hx (hψs hm)))]
    dsimp [k] at hcalc
    dsimp [C]
    convert hcalc using 1 <;> ring)
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

lemma mo171704_ac {g : ℝ → ℝ} (hg : Integrable g) (a b C : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => (∫ t in a..x, g t) + C) a b := by
  classical
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  have H := unifIntegrable_const (ι := Unit) (by norm_num : (1 : ENNReal) ≤ 1) (by simp)
    (memLp_one_iff_integrable.mpr hg)
  obtain ⟨δ, hδ, h⟩ := H (show 0 < ε/2 by positivity)
  refine ⟨δ, hδ, fun E hE hd => ?_⟩
  let s (i : ℕ) := uIoc (E.2 i).1 (E.2 i).2
  let S := ⋃ i ∈ Finset.range E.1, s i
  have hdj : (↑(Finset.range E.1) : Set ℕ).PairwiseDisjoint s := hE.2
  have hm : ∀ i ∈ Finset.range E.1, MeasurableSet (s i) := fun _ _ => measurableSet_uIoc
  have hSm : MeasurableSet S := by
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => hm i hi
  have hSv : volume S ≤ ENNReal.ofReal δ := by
    rw [measure_biUnion_finset hdj hm]
    simp only [s, Real.volume_uIoc, ← Real.dist_eq, dist_comm (E.2 _).2]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact ENNReal.ofReal_le_ofReal hd.le
  have hz := h () S hSm hSv
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hSm, eLpNorm_one_eq_lintegral_enorm] at hz
  have hsmall : (∫ t in S, ‖g t‖) ≤ ε/2 := by
    rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable.restrict]
    simpa [ENNReal.toReal_ofReal (show 0 ≤ ε/2 by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, ∫ t in s i, ‖g t‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (a := a) (b := (E.2 i).2) (c := (E.2 i).1) hg.intervalIntegrable hg.intervalIntegrable
      have he : (∫ t in a..(E.2 i).1, g t) + C -
          ((∫ t in a..(E.2 i).2, g t) + C) =
          ∫ t in (E.2 i).2..(E.2 i).1, g t := by linarith
      rw [Real.dist_eq, he, ← Real.norm_eq_abs]
      simpa only [s, uIoc_comm] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := g) (a := (E.2 i).2) (b := (E.2 i).1) (μ := volume))
    _ = ∫ t in S, ‖g t‖ := (integral_biUnion_finset _ hm hdj
      (fun _ _ => hg.norm.integrableOn)).symm
    _ < ε := by linarith

lemma mo171704_lipschitz_comp {a b : ℝ} {F f : ℝ → ℝ} {K : NNReal}
    (hF : AbsolutelyContinuousOnInterval F a b) (hf : LipschitzWith K f) :
    AbsolutelyContinuousOnInterval (fun x => f (F x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := hF (ε / ((K : ℝ) + 1)) (div_pos hε hK)
  refine ⟨δ, hδ, fun E hE hd => ?_⟩
  have hsmall := h E hE hd
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, ((K : ℝ) + 1) * dist (F (E.2 i).1) (F (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hf.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    _ < ε := by
      rw [← Finset.mul_sum]
      exact (lt_div_iff₀' hK).mp hsmall

lemma mo171704_ibp {a b : ℝ} (hab : a < b) {F v φ : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hD : ∀ᵐ x ∂volume.restrict (Ioo a b), HasDerivAt F (v x) x)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo a b) :
    ∫ x in Ioo a b, F x * deriv φ x = - ∫ x in Ioo a b, v x * φ x := by
  have hφ₁ : ContDiffOn ℝ 1 φ [[a,b]] := (hφ.of_le (by simp)).contDiffOn
  have hP : AbsolutelyContinuousOnInterval (fun x => F x * φ x) a b :=
    hF.mul hφ₁.absolutelyContinuousOnInterval
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hx => lt_irrefl a (hφs hx).1
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hx => lt_irrefl b (hφs hx).2
  have hft := hP.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, hφa, hφb] at hft
  simp only [mul_zero, sub_zero] at hft
  have he : deriv (fun x => F x * φ x) =ᵐ[volume.restrict (Ioo a b)]
      fun x => F x * deriv φ x + v x * φ x := by
    filter_upwards [hD] with x hx
    change deriv (F * φ) x = _
    simpa [add_comm, add_left_comm, add_assoc] using
      (hx.mul (hφ.differentiable (by simp) x).hasDerivAt).deriv
  have hi := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
    hP.intervalIntegrable_deriv).congr he
  have hl : IntegrableOn (fun x => F x * deriv φ x) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      ((hF.continuousOn.mul ((contDiff_infty_iff_deriv.mp hφ).2.continuous.continuousOn)).intervalIntegrable)
  have hr : IntegrableOn (fun x => v x * φ x) (Ioo a b) := by
    apply (hi.sub hl).congr
    exact Eventually.of_forall fun x => by
      change F x * deriv φ x + v x * φ x - F x * deriv φ x = _
      ring
  rw [integral_congr_ae he, integral_add hl hr] at hft
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_171704.main := by
  intro a b hab f hf hM u v hu hv hweak φ hφ hφc hφs
  obtain ⟨M, hM⟩ := hM
  let K : NNReal := ⟨M, (abs_nonneg _).trans (hM 0)⟩
  have hLip : LipschitzWith K f := lipschitzWith_of_nnnorm_deriv_le hf fun x => by
    change ‖deriv f x‖ ≤ M
    simpa [Real.norm_eq_abs] using hM x
  let g := (Ioo a b).indicator v
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioo).mpr hv
  have hD (C : ℝ) : ∀ᵐ x ∂volume.restrict (Ioo a b),
      HasDerivAt (fun y => (∫ t in a..y, g t) + C) (v x) x := by
    have H := ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable)
      (s := Ioo a b)
    filter_upwards [H, ae_restrict_mem measurableSet_Ioo] with x hx hxab
    simpa only [g, indicator_of_mem hxab] using (hx a).add_const C
  let F (x : ℝ) := (∫ t in a..x, g t) + 0
  have hF : AbsolutelyContinuousOnInterval F a b := mo171704_ac hg a b 0
  have hFi : IntegrableOn F (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hF.continuousOn.intervalIntegrable
  have hW (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ Ioo a b) :
      ∫ x in Ioo a b, (u x - F x) * deriv ψ x = 0 := by
    have hcont := (contDiff_infty_iff_deriv.mp hψ).2.continuous
    have hi₁ := mo171704_mul_integrable hu hcont
    have hi₂ := mo171704_mul_integrable hFi hcont
    have h₁ : Integrable (fun x => u x * deriv ψ x) (volume.restrict (Ioo a b)) :=
      hi₁.congr (Eventually.of_forall fun x => mul_comm _ _)
    have h₂ : Integrable (fun x => F x * deriv ψ x) (volume.restrict (Ioo a b)) :=
      hi₂.congr (Eventually.of_forall fun x => mul_comm _ _)
    simp only [sub_mul]
    rw [integral_sub h₁ h₂,
      hweak ψ hψ hψc hψs, mo171704_ibp hab hF (hD 0) hψ hψs, sub_self]
  obtain ⟨C, hC⟩ := mo171704_const hab (hu.sub hFi) hW
  let U (x : ℝ) := (∫ t in a..x, g t) + C
  have hU : u =ᵐ[volume.restrict (Ioo a b)] U := by
    filter_upwards [hC] with x hx
    change u x - F x = C at hx
    simpa only [F, U, add_zero, add_comm C] using (sub_eq_iff_eq_add.mp hx)
  have hchain : ∀ᵐ x ∂volume.restrict (Ioo a b),
      HasDerivAt (fun y => f (U y)) (deriv f (U x) * v x) x := by
    filter_upwards [hD C] with x hx
    exact (hf (U x)).hasDerivAt.comp x hx
  calc
    _ = ∫ x in Ioo a b, f (U x) * deriv φ x := integral_congr_ae (by
      filter_upwards [hU] with x hx
      rw [hx])
    _ = - ∫ x in Ioo a b, (deriv f (U x) * v x) * φ x :=
      mo171704_ibp hab (mo171704_lipschitz_comp (mo171704_ac hg a b C) hLip) hchain hφ hφs
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hU] with x hx
      rw [hx]
