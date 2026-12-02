import OMAStatements.S_mo_233437

open MeasureTheory Set
open OMA.S_mo_233437 (logTransform)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The two crossing bounds give affine bounds on the upper tail of (Y). -/
private lemma tail_comparison {X Y : Ω → ℝ} {b k : ℝ}
    (hX : Measurable X)
    (hup : μ.real {ω | X ω < b ∧ b ≤ Y ω} ≤ k * μ.real {ω | X ω < b})
    (hdown : μ.real {ω | Y ω < b ∧ b ≤ X ω} ≤ k * μ.real {ω | b ≤ X ω}) :
    (1 - k) * μ.real {ω | b ≤ X ω} ≤ μ.real {ω | b ≤ Y ω} ∧
      μ.real {ω | b ≤ Y ω} ≤ k + (1 - k) * μ.real {ω | b ≤ X ω} := by
  let A : Set Ω := {ω | b ≤ X ω}
  let B : Set Ω := {ω | b ≤ Y ω}
  have hAc : Aᶜ = {ω | X ω < b} := by ext ω; simp [A, not_le]
  have hBA : B \ A = {ω | X ω < b ∧ b ≤ Y ω} := by
    ext ω
    simp [A, B, and_comm, not_le]
  have hAB : A \ B = {ω | Y ω < b ∧ b ≤ X ω} := by
    ext ω
    simp [A, B, and_comm, not_le]
  have hcompl : μ.real Aᶜ = 1 - μ.real A := by
    rw [measureReal_compl (measurableSet_le measurable_const hX), probReal_univ]
  have h₁ : μ.real A - μ.real B ≤ μ.real (A \ B) := le_measureReal_sdiff
  have h₂ : μ.real B - μ.real A ≤ μ.real (B \ A) := le_measureReal_sdiff
  rw [hBA] at h₂
  rw [hAB] at h₁
  rw [← hAc, hcompl] at hup
  exact ⟨by linarith, by linarith⟩

private lemma integrable_of_ae_mem_Icc {U : Ω → ℝ} {L : ℝ} (hU : Measurable U)
    (hUb : ∀ᵐ ω ∂μ, U ω ∈ Icc 0 L) : Integrable U μ := by
  refine Integrable.of_bound hU.aestronglyMeasurable L ?_
  filter_upwards [hUb] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
  exact hω.2

/-- Integrating the tail difference controls the difference of means. -/
private lemma mean_close {U V : Ω → ℝ} {L k : ℝ} (hL : 0 ≤ L)
    (hU : Measurable U) (hV : Measurable V)
    (hUb : ∀ᵐ ω ∂μ, U ω ∈ Icc 0 L) (hVb : ∀ᵐ ω ∂μ, V ω ∈ Icc 0 L)
    (htail : ∀ t ∈ Ioc 0 L, |μ.real {ω | t ≤ V ω} - μ.real {ω | t ≤ U ω}| ≤ k) :
    |(∫ ω, V ω ∂μ) - (∫ ω, U ω ∂μ)| ≤ k * L := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have tail_integrable (W : Ω → ℝ) :
      IntegrableOn (fun t : ℝ ↦ μ.real {ω | t ≤ W ω}) (Ioc 0 L) := by
    -- adapted from `survivalProbability_antitone` in proofs/mo-142880.R1.H1.lean
    have hanti : Antitone (fun t : ℝ ↦ μ.real {ω | t ≤ W ω}) := by
      intro s t hst
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      exact hst.trans hω
    exact Integrable.of_bound hanti.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  rw [(integrable_of_ae_mem_Icc hU hUb).integral_eq_integral_Ioc_meas_le
        (hUb.mono fun _ h ↦ h.1) (hUb.mono fun _ h ↦ h.2),
      (integrable_of_ae_mem_Icc hV hVb).integral_eq_integral_Ioc_meas_le
        (hVb.mono fun _ h ↦ h.1) (hVb.mono fun _ h ↦ h.2),
      ← integral_sub (tail_integrable V) (tail_integrable U),
      ← Real.norm_eq_abs]
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc 0 L),
      ‖μ.real {ω | t ≤ V ω} - μ.real {ω | t ≤ U ω}‖ ≤ k := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using htail t ht
  simpa [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, hL] using
    (norm_integral_le_of_norm_le_const hbound)

theorem OMA.solution : type_of% @OMA.S_mo_233437.main := by
  intro Ω _ μ _ X Y M k hM hk _ hX hY hsupport hcross
  let L := logTransform M
  let U := logTransform ∘ X
  let V := logTransform ∘ Y
  have hlog_mono : MonotoneOn logTransform (Ici 0) := by
    intro x hx y hy hxy
    exact Real.log_le_log (by linarith [hx.out]) (by linarith)
  have hlog0 : logTransform 0 = 0 := by simp [logTransform]
  have hL : 0 ≤ L := by
    rw [← hlog0]
    exact hlog_mono (mem_Ici.mpr le_rfl) hM.le hM.le
  have hU : Measurable U := Real.measurable_log.comp (measurable_const.add hX)
  have hV : Measurable V := Real.measurable_log.comp (measurable_const.add hY)
  have hlog_bdd {x : ℝ} (hx : x ∈ Ioc 0 M) : logTransform x ∈ Icc 0 L := by
    exact ⟨hlog0 ▸ hlog_mono (mem_Ici.mpr le_rfl) hx.1.le hx.1.le, hlog_mono hx.1.le hM.le hx.2⟩
  have hUb : ∀ᵐ ω ∂μ, U ω ∈ Icc 0 L := hsupport.mono fun _ h ↦ hlog_bdd h.1
  have hVb : ∀ᵐ ω ∂μ, V ω ∈ Icc 0 L := hsupport.mono fun _ h ↦ hlog_bdd h.2
  have ht1 : ∀ t ∈ Ioc 0 L, |μ.real {ω | t ≤ V ω} - μ.real {ω | t ≤ U ω}| ≤ k := by
    intro t ht
    let b := Real.exp t - 1
    have hb : b ∈ Ioc 0 M := by
      have hpos := Real.exp_lt_exp.mpr ht.1
      have hle := Real.exp_le_exp.mpr ht.2
      rw [Real.exp_zero] at hpos
      change Real.exp t ≤ Real.exp (Real.log (1 + M)) at hle
      rw [Real.exp_log (by linarith)] at hle
      exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
    have hequiv {x : ℝ} (hx : x ∈ Ioc 0 M) : t ≤ logTransform x ↔ b ≤ x := by
      have hpos : 0 < 1 + x := by linarith [hx.1]
      rw [logTransform, ← Real.log_exp t, Real.log_le_log_iff (Real.exp_pos _) hpos]
      constructor <;> intro h <;> dsimp [b] at * <;> linarith
    have hUtail : μ.real {ω | t ≤ U ω} = μ.real {ω | b ≤ X ω} :=
      measureReal_congr (hsupport.mono fun _ h ↦ propext (hequiv h.1))
    have hVtail : μ.real {ω | t ≤ V ω} = μ.real {ω | b ≤ Y ω} :=
      measureReal_congr (hsupport.mono fun _ h ↦ propext (hequiv h.2))
    rw [hUtail, hVtail, abs_le]
    obtain ⟨hl, hu⟩ := tail_comparison hX (hcross b hb).1 (hcross b hb).2
    have hn : 0 ≤ μ.real {ω | b ≤ X ω} := measureReal_nonneg
    have hle : μ.real {ω | b ≤ X ω} ≤ 1 := measureReal_le_one
    constructor <;> nlinarith [mul_nonneg hk.le hn, mul_nonneg hk.le (sub_nonneg.mpr hle)]
  have hmean := mean_close hL hU hV hUb hVb ht1
  refine ⟨hmean, ?_⟩
  have sq_bdd {W : Ω → ℝ} (hWb : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
      ∀ᵐ ω ∂μ, W ω ^ 2 ∈ Icc 0 (L ^ 2) :=
    hWb.mono fun _ h ↦ ⟨sq_nonneg _, (sq_le_sq₀ h.1 hL).mpr h.2⟩
  have ht2 : ∀ t ∈ Ioc 0 (L ^ 2),
      |μ.real {ω | t ≤ V ω ^ 2} - μ.real {ω | t ≤ U ω ^ 2}| ≤ k := by
    intro t ht
    have hs : Real.sqrt t ∈ Ioc 0 L :=
      ⟨Real.sqrt_pos.mpr ht.1, (Real.sqrt_le_left hL).mpr ht.2⟩
    have tail_sq {W : Ω → ℝ} (hWb : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
        μ.real {ω | t ≤ W ω ^ 2} = μ.real {ω | Real.sqrt t ≤ W ω} :=
      measureReal_congr (hWb.mono fun _ h ↦ propext (Real.sqrt_le_left h.1).symm)
    rw [tail_sq hUb, tail_sq hVb]
    exact ht1 _ hs
  have hsecond := mean_close (sq_nonneg L) (hU.pow_const 2) (hV.pow_const 2)
    (sq_bdd hUb) (sq_bdd hVb) ht2
  have mean_bdd {W : Ω → ℝ} (hW : Measurable W) (hWb : ∀ᵐ ω ∂μ, W ω ∈ Icc 0 L) :
      (∫ ω, W ω ∂μ) ∈ Icc 0 L := by
    refine ⟨integral_nonneg_of_ae (hWb.mono fun _ h ↦ h.1), ?_⟩
    simpa using integral_mono_ae (integrable_of_ae_mem_Icc hW hWb) (integrable_const L)
      (hWb.mono fun _ h ↦ h.2)
  let a := ∫ ω, V ω ∂μ
  let c := ∫ ω, U ω ∂μ
  have ha : a ∈ Icc 0 L := mean_bdd hV hVb
  have hc : c ∈ Icc 0 L := mean_bdd hU hUb
  have hsqmean : |a ^ 2 - c ^ 2| ≤ (k * L) * (2 * L) := by
    rw [show a ^ 2 - c ^ 2 = (a - c) * (a + c) by ring,
      abs_mul, abs_of_nonneg (add_nonneg ha.1 hc.1)]
    exact mul_le_mul hmean (by linarith [ha.2, hc.2]) (add_nonneg ha.1 hc.1)
      (mul_nonneg hk.le hL)
  let s := (∫ ω, V ω ^ 2 ∂μ) - (∫ ω, U ω ^ 2 ∂μ)
  change |((∫ ω, V ω ^ 2 ∂μ) - a ^ 2) - ((∫ ω, U ω ^ 2 ∂μ) - c ^ 2)| ≤ 3 * k * L ^ 2
  rw [show ((∫ ω, V ω ^ 2 ∂μ) - a ^ 2) - ((∫ ω, U ω ^ 2 ∂μ) - c ^ 2) =
    s - (a ^ 2 - c ^ 2) by dsimp [s]; ring]
  calc
    |s - (a ^ 2 - c ^ 2)| ≤ |s| + |a ^ 2 - c ^ 2| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le s 0 (a ^ 2 - c ^ 2)
    _ ≤ k * L ^ 2 + (k * L) * (2 * L) := add_le_add hsecond hsqmean
    _ = 3 * k * L ^ 2 := by ring
