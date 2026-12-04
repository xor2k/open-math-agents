import OMAStatements.S_mo_419577
open OMA.S_mo_419577
open MeasureTheory Filter Set
open scoped ENNReal Topology

private def weighted (w f : ℝ → ℝ) : ℝ → ℝ := fun x => w x * f x

private lemma weighted_add (w f g : ℝ → ℝ) :
    weighted w (f + g) = weighted w f + weighted w g := by
  funext x
  exact mul_add (w x) (f x) (g x)

private lemma weighted_sub (w f g : ℝ → ℝ) :
    weighted w (f - g) = weighted w f - weighted w g := by
  funext x
  exact mul_sub (w x) (f x) (g x)

private lemma weighted_smul (w f : ℝ → ℝ) (c : ℝ) :
    weighted w (c • f) = c • weighted w f := by
  funext x
  change w x * (c * f x) = c * (w x * f x)
  ring

private lemma weighted_qbfs (w : ℝ → ℝ) (hm : Measurable w) (hw : ∀ x, 0 < w x)
    (h1 : MemLp w 1 μ01) :
    IsQBFS {f | MemLp (weighted w f) 1 μ01}
      (fun f => (eLpNorm (weighted w f) 1 μ01).toReal) := by
  have inv_meas : AEStronglyMeasurable w⁻¹ μ01 := hm.inv.aestronglyMeasurable
  have inv_left (f : ℝ → ℝ) : weighted w⁻¹ (weighted w f) = f := by
    funext x
    change (w x)⁻¹ * (w x * f x) = f x
    rw [← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul]
  have inv_right (f : ℝ → ℝ) : weighted w (weighted w⁻¹ f) = f := by
    funext x
    change w x * ((w x)⁻¹ * f x) = f x
    rw [← mul_assoc, mul_inv_cancel₀ (hw x).ne', one_mul]
  have sub_norm (f g : ℝ → ℝ) (hf : MemLp (weighted w f) 1 μ01)
      (hg : MemLp (weighted w g) 1 μ01) :
      (eLpNorm (weighted w (f - g)) 1 μ01).toReal =
        ‖hf.toLp (weighted w f) - hg.toLp (weighted w g)‖ := by
    rw [weighted_sub, ← hf.toLp_sub hg, Lp.norm_toLp]
  unfold IsQBFS
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [← inv_left f]
    exact inv_meas.mul hf.aestronglyMeasurable
  · have h : weighted w 0 = 0 := by
      funext x
      exact mul_zero (w x)
    rw [h]
    exact MemLp.zero
  · intro f hf g hg
    rw [weighted_add]
    exact hf.add hg
  · intro c f hf
    rw [weighted_smul]
    exact hf.const_smul c
  · intro f hf
    exact ENNReal.toReal_nonneg
  · intro f hf
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hf.eLpNorm_lt_top.ne,
      eLpNorm_eq_zero_iff hf.aestronglyMeasurable one_ne_zero]
    constructor <;> intro h
    · filter_upwards [h] with x hx
      exact (mul_eq_zero.mp hx).resolve_left (hw x).ne'
    · filter_upwards [h] with x hx
      simp [weighted, hx]
  · intro c f hf
    rw [weighted_smul, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c)]
  · refine ⟨1, le_rfl, ?_⟩
    intro f hf g hg
    rw [one_mul, weighted_add, ← Lp.norm_toLp _ (hf.add hg), hf.toLp_add hg,
      ← Lp.norm_toLp _ hf, ← Lp.norm_toLp _ hg]
    exact norm_add_le _ _
  · intro f hf g hg hfg
    have hb : ∀ᵐ x ∂μ01, ‖weighted w g x‖ ≤ ‖weighted w f x‖ := by
      filter_upwards [hfg] with x hx
      simpa only [weighted, norm_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left hx (abs_nonneg (w x))
    exact ⟨hf.mono (hm.aestronglyMeasurable.mul hg) hb,
      ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_ae hb)⟩
  · intro u hu hc
    let v : ℕ → Lp ℝ 1 μ01 := fun n => (hu n).toLp (weighted w (u n))
    have hv : CauchySeq v := by
      refine Metric.cauchySeq_iff.mpr ?_
      intro ε hε
      obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      change ‖(hu m).toLp _ - (hu n).toLp _‖ < ε
      rw [← sub_norm _ _ (hu m) (hu n)]
      exact hM m hm n hn
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hv
    let g : ℝ → ℝ := weighted w⁻¹ (a : ℝ → ℝ)
    have hga : weighted w g = (a : ℝ → ℝ) := inv_right _
    have hg : MemLp (weighted w g) 1 μ01 := by
      rw [hga]
      exact Lp.memLp a
    have heq : hg.toLp (weighted w g) = a := by
      apply Lp.ext
      simpa only [hga] using hg.coeFn_toLp
    refine ⟨g, hg, ?_⟩
    have hh := tendsto_iff_norm_sub_tendsto_zero.mp ha
    convert hh using 1
    funext n
    rw [sub_norm _ _ (hu n) hg, heq]
  · have h : weighted w (fun _ => 1) = w := by
      funext x
      exact mul_one (w x)
    rwa [h]

private lemma constant_memLp : MemLp (fun _ : ℝ => (1 : ℝ)) 1 μ01 := by
  let : IsFiniteMeasure μ01 := ⟨by simp [μ01, Real.volume_Icc]⟩
  exact memLp_const 1

private lemma witness_not_memLp (p : ℝ) (hp : 0 < p) :
    ¬ MemLp (fun x : ℝ => Real.exp x⁻¹) (ENNReal.ofReal p) μ01 := by
  let witness : ℝ → ℝ := fun x => Real.exp x⁻¹
  change ¬ MemLp witness (ENNReal.ofReal p) μ01
  intro h
  let F : ℝ → ℝ≥0∞ := fun x => ‖witness x‖ₑ ^ p
  let I : ℝ≥0∞ := ∫⁻ x, F x ∂μ01
  have hI : I < ∞ := by
    have hh := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (f := witness) (μ := μ01) (p := ENNReal.ofReal p)
      (by simp [not_le.mpr hp]) ENNReal.ofReal_ne_top).mp h.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofReal hp.le] using hh
  let M := I.toReal
  let t : ℝ := min 1 (p ^ 2 / (2 * (M + 1)))
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hden : 0 < 2 * (M + 1) := by positivity
  have ht : 0 < t := by
    dsimp [t]
    exact lt_min zero_lt_one (div_pos (pow_pos hp _) hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  let C : ℝ := (p / t) ^ 2 / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpt : 0 ≤ p / t := div_nonneg hp.le ht.le
  have hpoint : ∀ x ∈ Ioo (0 : ℝ) t, ENNReal.ofReal C ≤ F x := by
    intro x hx
    have hinv : t⁻¹ ≤ x⁻¹ := inv_anti₀ hx.1 hx.2.le
    have hptx : p / t ≤ x⁻¹ * p := by
      rw [div_eq_mul_inv, mul_comm p]
      exact mul_le_mul_of_nonneg_right hinv hp.le
    have hsquare : (p / t) ^ 2 ≤ (x⁻¹ * p) ^ 2 := by
      gcongr
    have hxp : 0 ≤ x⁻¹ * p := hpt.trans hptx
    have hexp := Real.quadratic_le_exp_of_nonneg hxp
    refine (ENNReal.ofReal_le_ofReal (show C ≤ Real.exp (x⁻¹ * p) by
      dsimp [C]
      linarith)).trans_eq ?_
    change ENNReal.ofReal (Real.exp (x⁻¹ * p)) = ‖Real.exp x⁻¹‖ₑ ^ p
    rw [Real.enorm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg
      (Real.exp_pos _).le hp.le, Real.exp_mul]
  have hsub : Ioo (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hx.1.le, hx.2.le.trans ht1⟩
  have hvol : μ01 (Ioo (0 : ℝ) t) = ENNReal.ofReal t := by
    simp only [μ01, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub,
      Real.volume_Ioo, sub_zero]
  have hbound : ENNReal.ofReal (C * t) ≤ I := by
    rw [ENNReal.ofReal_mul hC, ← hvol, ← Measure.restrict_apply_univ,
      ← lintegral_const, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono ?_
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) t
    · simpa only [Set.indicator_of_mem hx] using hpoint x hx
    · simp [Set.indicator_of_notMem hx]
  have hreal := ENNReal.toReal_mono hI.ne hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg hC ht.le)] at hreal
  change C * t ≤ M at hreal
  have htM : t * (2 * (M + 1)) ≤ p ^ 2 :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_right hreal (show 0 ≤ 2 * t by positivity)
  have hcancel : C * t * (2 * t) = p ^ 2 := by
    dsimp [C]
    field_simp
  rw [hcancel] at hmul
  nlinarith only [htM, hmul, ht]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419577.main) := by
  intro h
  let weight : ℝ → ℝ := fun x => Real.exp (-x⁻¹)
  let witness : ℝ → ℝ := fun x => Real.exp x⁻¹
  have hm : Measurable weight := measurable_id.inv.neg.exp
  have hw (x : ℝ) : 0 < weight x := Real.exp_pos _
  have hweight : MemLp weight 1 μ01 := by
    apply constant_memLp.mono hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    have hx0 : 0 ≤ x := hx.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw x), abs_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hx0))
  have hwitness : MemLp (weighted weight witness) 1 μ01 := by
    have heq : weighted weight witness = fun _ => 1 := by
      funext x
      change Real.exp (-x⁻¹) * Real.exp x⁻¹ = 1
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [heq]
    exact constant_memLp
  obtain ⟨p, hp, hall⟩ := h _ _ (weighted_qbfs weight hm hw hweight)
  exact witness_not_memLp p hp (hall witness hwitness)
