import OMAStatements.S_mo_432194

open MeasureTheory Filter Topology InformationTheory
open scoped ENNReal BoundedContinuousFunction

open OMA.S_mo_432194

namespace OMA

section Gibbs

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

private noncomputable def gibbs (μ : Measure Ω) (f : Ω →ᵇ ℝ) (ε : ℝ) : Measure Ω :=
  μ.tilted (fun x => f x / ε)

private noncomputable def logPartition (μ : Measure Ω) (f : Ω →ᵇ ℝ) (ε : ℝ) : ℝ :=
  ε * Real.log (∫ x, Real.exp (f x / ε) ∂μ)

private lemma integrable_exp_scaled (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω →ᵇ ℝ) (ε : ℝ) : Integrable (fun x => Real.exp (f x / ε)) μ := by
  refine Integrable.of_bound (Real.continuous_exp.comp (f.continuous.div_const ε)).measurable.aestronglyMeasurable
    (Real.exp (‖f‖ / |ε|)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    f x / ε ≤ |f x / ε| := le_abs_self _
    _ = ‖f x‖ / |ε| := by rw [abs_div, Real.norm_eq_abs]
    _ ≤ _ := div_le_div_of_nonneg_right (f.norm_coe_le_norm x) (abs_nonneg _)

private lemma gibbs_prob (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω →ᵇ ℝ) (ε : ℝ) :
    IsProbabilityMeasure (gibbs μ f ε) :=
  isProbabilityMeasure_tilted (integrable_exp_scaled μ f ε)

omit [OpensMeasurableSpace Ω] in
private lemma gibbs_ac (μ : Measure Ω) (f : Ω →ᵇ ℝ) (ε : ℝ) : gibbs μ f ε ≪ μ :=
  tilted_absolutelyContinuous _ _

private lemma gibbs_llr (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω →ᵇ ℝ) (ε : ℝ) :
    Integrable (llr (gibbs μ f ε) μ) (gibbs μ f ε) ∧
      (∫ x, llr (gibbs μ f ε) μ x ∂(gibbs μ f ε)) =
        (∫ x, f x ∂(gibbs μ f ε)) / ε - Real.log (∫ x, Real.exp (f x / ε) ∂μ) := by
  have := gibbs_prob μ f ε
  have h_eq : llr (gibbs μ f ε) μ =ᵐ[gibbs μ f ε]
      fun x => f x / ε - Real.log (∫ y, Real.exp (f y / ε) ∂μ) :=
    (gibbs_ac μ f ε).ae_le (log_rnDeriv_tilted_left_self (integrable_exp_scaled μ f ε))
  have hf := (f.integrable (gibbs μ f ε)).div_const ε
  refine ⟨(integrable_congr h_eq).2 (hf.sub (integrable_const _)), ?_⟩
  rw [integral_congr_ae h_eq, integral_sub hf (integrable_const _), integral_div]
  simp

private lemma scaled_kl_gibbs (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε * klDiv (gibbs μ f ε) μ =
      ENNReal.ofReal ((∫ x, f x ∂(gibbs μ f ε)) - logPartition μ f ε) := by
  have := gibbs_prob μ f ε
  obtain ⟨h_int, h_llr⟩ := gibbs_llr μ f ε
  rw [klDiv_of_ac_of_integrable (gibbs_ac μ f ε) h_int, probReal_univ, probReal_univ,
    add_sub_cancel_right, h_llr, ← ENNReal.ofReal_mul hε.le]
  congr 1
  unfold logPartition
  field_simp

/-- The gap in the Gibbs variational inequality is the relative entropy to the new tilt. -/
private lemma gibbs_comparison (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, g x ∂(gibbs μ f ε)) - (∫ x, f x ∂(gibbs μ f ε)) ≤
      logPartition μ g ε - logPartition μ f ε := by
  have := gibbs_prob μ f ε
  have : IsProbabilityMeasure (μ.tilted (fun x => g x / ε)) := gibbs_prob μ g ε
  obtain ⟨h_int, h_llr⟩ := gibbs_llr μ f ε
  have h_exp := integrable_exp_scaled μ g ε
  have hg := (g.integrable (gibbs μ f ε)).div_const ε
  have h_ac := gibbs_ac μ f ε
  have h_nonneg := integral_llr_add_sub_measure_univ_nonneg
    (h_ac.trans (absolutelyContinuous_tilted h_exp))
    (integrable_llr_tilted_right h_ac hg h_int h_exp)
  simp only [probReal_univ, add_sub_cancel_right] at h_nonneg
  rw [integral_llr_tilted_right h_ac hg h_exp h_int, h_llr, integral_div] at h_nonneg
  have h_scaled := mul_nonneg hε.le h_nonneg
  simp only [mul_add, mul_sub, mul_div_cancel₀ _ hε.ne'] at h_scaled
  unfold logPartition
  linarith

end Gibbs

section Laplace

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

private noncomputable def score (f : Ω →ᵇ ℝ) (I : Ω → ℝ≥0∞) (x : Ω) : EReal :=
  (f x : EReal) - (I x : EReal)

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma score_coe {f : Ω →ᵇ ℝ} {I : Ω → ℝ≥0∞} {x : Ω} (hx : I x ≠ ∞) :
    score f I x = ((f x - (I x).toReal : ℝ) : EReal) := by
  rw [score, EReal.coe_sub, EReal.coe_ennreal_toReal hx]

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma score_top {f : Ω →ᵇ ℝ} {I : Ω → ℝ≥0∞} {x : Ω} (hx : I x = ∞) :
    score f I x = ⊥ := by simp [score, hx]

omit [OpensMeasurableSpace Ω] in
private lemma opt_rate_ne_top {μ₀ : ℝ → Measure Ω} {I : Ω → ℝ≥0∞}
    (h : GoodLaplace μ₀ I) {f : Ω →ᵇ ℝ} {w : Ω} (hw : IsOpt f I w) : I w ≠ ∞ := by
  have h_zero := h.2.2.2 (0 : Ω →ᵇ ℝ)
  have h_const : Tendsto (fun _ : ℝ => (0 : EReal)) (𝓝[>] 0)
      (𝓝 (⨆ x, score (0 : Ω →ᵇ ℝ) I x)) := by
    have : ∀ ε, IsProbabilityMeasure (μ₀ ε) := h.1
    simpa [score] using h_zero
  have h_zero_sup := tendsto_nhds_unique h_const tendsto_const_nhds
  intro h_top
  have h_all (x : Ω) : I x = ∞ := by
    by_contra hx
    have h_le : score f I x ≤ score f I w := hw x
    rw [score_top h_top, score_coe hx] at h_le
    exact (not_le_of_gt (EReal.bot_lt_coe _)) h_le
  have h_bot : (⨆ x, score (0 : Ω →ᵇ ℝ) I x) = ⊥ := by
    simp [score_top (h_all _)]
  rw [h_bot] at h_zero_sup
  exact EReal.coe_ne_bot 0 h_zero_sup.symm

omit [OpensMeasurableSpace Ω] in
private lemma tendsto_logPartition {μ₀ : ℝ → Measure Ω} {I : Ω → ℝ≥0∞}
    (h : GoodLaplace μ₀ I) {f : Ω →ᵇ ℝ} {w : Ω} (hw : IsOpt f I w) (hwI : I w ≠ ∞) :
    Tendsto (fun ε => logPartition (μ₀ ε) f ε) (𝓝[>] 0) (𝓝 (f w - (I w).toReal)) := by
  have h_sup : (⨆ x, score f I x) = score f I w :=
    le_antisymm (iSup_le hw) (le_iSup (score f I) w)
  apply EReal.tendsto_coe.mp
  rw [← score_coe hwI, ← h_sup]
  exact h.2.2.2 f

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
private lemma upperSemicontinuous_score (f : Ω →ᵇ ℝ) {I : Ω → ℝ≥0∞}
    (hI : LowerSemicontinuous I) : UpperSemicontinuous (score f I) := by
  have hf : Continuous (fun x => (f x : EReal)) := continuous_coe_real_ereal.comp f.continuous
  have h_neg : UpperSemicontinuous (fun x => -(I x : EReal)) :=
    (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone hI
      (fun _ _ h => EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h))
  exact hf.upperSemicontinuous.add' h_neg (fun x =>
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)))

omit [OpensMeasurableSpace Ω] in
/-- The objective has a strict gap wherever `f` stays away from its common value on the optimizers. -/
private lemma score_gap {μ₀ : ℝ → Measure Ω} {I : Ω → ℝ≥0∞}
    (h : GoodLaplace μ₀ I) {f : Ω →ᵇ ℝ} {w : Ω} (hw : IsOpt f I w) (hwI : I w ≠ ∞)
    (hconst : ∀ x, IsOpt f I x → f x = f w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, b < f w - (I w).toReal ∧
      ∀ x, δ ≤ |f x - f w| → score f I x ≤ (b : EReal) := by
  let m := f w - (I w).toReal
  let R : NNReal := ⟨‖f‖ + |m| + 1, by positivity⟩
  let K : Set Ω := {x | I x ≤ (R : ℝ≥0∞)} ∩ {x | δ ≤ |f x - f w|}
  have hK : IsCompact K := (h.2.2.1 R).inter_right
    (isClosed_le continuous_const (continuous_abs.comp (f.continuous.sub continuous_const)))
  have h_out (x : Ω) (hx : ¬ I x ≤ (R : ℝ≥0∞)) :
      score f I x ≤ ((m - 1 : ℝ) : EReal) := by
    by_cases htop : I x = ∞
    · rw [score_top htop]
      exact bot_le
    · have hrate : ‖f‖ + |m| + 1 ≤ (I x).toReal := by
        change (R : ℝ) ≤ (I x).toReal
        rw [← ENNReal.coe_toReal]
        exact ENNReal.toReal_mono htop (le_of_not_ge hx)
      have hfx : f x ≤ ‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm x)
      rw [score_coe htop, EReal.coe_le_coe_iff]
      linarith [neg_abs_le m]
  by_cases hne : K.Nonempty
  · obtain ⟨y, hy, hymax⟩ :=
      UpperSemicontinuousOn.exists_isMaxOn hne hK
        ((upperSemicontinuous_score f h.2.1).upperSemicontinuousOn K)
    have hyI : I y ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hy.1
    have hy_lt : f y - (I y).toReal < m := by
      apply EReal.coe_lt_coe_iff.mp
      rw [← score_coe hyI, ← score_coe hwI]
      refine lt_of_le_of_ne (hw y) fun heq => ?_
      have hyopt : IsOpt f I y := fun x => (hw x).trans_eq heq.symm
      have hyδ : δ ≤ |f y - f w| := hy.2
      rw [hconst y hyopt, sub_self, abs_zero] at hyδ
      exact hδ.not_ge hyδ
    refine ⟨max (m - 1) (f y - (I y).toReal), max_lt (by linarith) hy_lt, ?_⟩
    intro x hx
    by_cases hxI : I x ≤ (R : ℝ≥0∞)
    · exact (hymax ⟨hxI, hx⟩).trans (by
        rw [score_coe hyI, EReal.coe_le_coe_iff]
        exact le_max_right _ _)
    · exact (h_out x hxI).trans (EReal.coe_le_coe (le_max_left _ _))
  · refine ⟨m - 1, by linarith, fun x hx => h_out x ?_⟩
    exact fun hxI => hne ⟨x, hxI, hx⟩

/-- A perturbation that vanishes near the common optimizer value bounds the mean error. -/
private lemma claimMean_of_constant {μ₀ : ℝ → Measure Ω} {I : Ω → ℝ≥0∞}
    (h : GoodLaplace μ₀ I) {f : Ω →ᵇ ℝ} {w : Ω} (hw : IsOpt f I w) (hwI : I w ≠ ∞)
    (hconst : ∀ x, IsOpt f I x → f x = f w) : ClaimMean μ₀ f w := by
  rw [ClaimMean, Metric.tendsto_nhds]
  intro d hd
  let δ := d / 2
  have hδ : 0 < δ := half_pos hd
  obtain ⟨b, hb, hgap⟩ := score_gap h hw hwI hconst hδ
  let m := f w - (I w).toReal
  let v := f - BoundedContinuousFunction.const Ω (f w)
  let a := v ⊔ -v
  let u := (a - BoundedContinuousFunction.const Ω δ) ⊔ 0
  have ha (x : Ω) : a x = |f x - f w| := by
    change max (f x - f w) (-(f x - f w)) = _
    exact abs_eq_max_neg.symm
  have hu (x : Ω) : u x = max (|f x - f w| - δ) 0 := by
    change max (a x - δ) 0 = _
    rw [ha]
  have hu_zero (x : Ω) (hx : |f x - f w| ≤ δ) : u x = 0 := by
    rw [hu, max_eq_right (sub_nonpos.mpr hx)]
  let k := (m - b) / (‖u‖ + 1)
  have hk : 0 < k := div_pos (sub_pos.mpr hb) (by positivity)
  let g := f + k • u
  have hg (x : Ω) : g x = f x + k * u x := rfl
  have hgw : g w = f w := by simp [hg, hu, hδ.le]
  have hgopt : IsOpt g I w := by
    intro x
    change score g I x ≤ score g I w
    rw [score_coe hwI, hgw]
    by_cases hnear : |f x - f w| ≤ δ
    · have heq : score g I x = score f I x := by simp [score, hg, hu_zero x hnear]
      rw [heq, ← score_coe hwI]
      exact hw x
    · by_cases hxI : I x = ∞
      · rw [score_top hxI]
        exact bot_le
      have hxb := hgap x (le_of_lt (lt_of_not_ge hnear))
      rw [score_coe hxI, EReal.coe_le_coe_iff] at hxb
      have hu_bound : u x ≤ ‖u‖ + 1 := (le_abs_self _).trans <| by
        rw [← Real.norm_eq_abs]
        exact (u.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)
      have hmul := mul_le_mul_of_nonneg_left hu_bound hk.le
      have hprod : k * (‖u‖ + 1) = m - b := div_mul_cancel₀ _ (by positivity)
      rw [hprod] at hmul
      rw [score_coe hxI, hg, EReal.coe_le_coe_iff]
      change _ ≤ m
      linarith
  have hg_lim : Tendsto (fun ε => logPartition (μ₀ ε) g ε) (𝓝[>] 0) (𝓝 m) := by
    simpa only [hgw] using tendsto_logPartition h hgopt hwI
  have hf_lim : Tendsto (fun ε => logPartition (μ₀ ε) f ε) (𝓝[>] 0) (𝓝 m) :=
    tendsto_logPartition h hw hwI
  have hdiff : Tendsto (fun ε => (logPartition (μ₀ ε) g ε - logPartition (μ₀ ε) f ε) / k)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, zero_div] using ((hg_lim.sub hf_lim).div_const k)
  filter_upwards [hdiff.eventually (gt_mem_nhds hδ),
    (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)] with ε hsmall hε
  let μ := μ₀ ε
  let ν := gibbs μ f ε
  have : IsProbabilityMeasure μ := h.1 ε
  have : IsProbabilityMeasure ν := gibbs_prob μ f ε
  have h_int_u : (∫ x, u x ∂ν) ≤ (logPartition μ g ε - logPartition μ f ε) / k := by
    have hg_int : (∫ x, g x ∂ν) = (∫ x, f x ∂ν) + k * (∫ x, u x ∂ν) := by
      simp only [hg]
      rw [integral_add (f.integrable ν) ((u.integrable ν).const_mul k), integral_const_mul]
    have hcompare := gibbs_comparison μ f g hε
    change (∫ x, g x ∂ν) - (∫ x, f x ∂ν) ≤ _ at hcompare
    rw [hg_int] at hcompare
    apply (le_div_iff₀ hk).2
    linarith
  have h_abs : |(∫ x, f x ∂ν) - f w| ≤ δ + ∫ x, u x ∂ν := by
    calc
      |(∫ x, f x ∂ν) - f w| = |∫ x, f x - f w ∂ν| := by
        rw [integral_sub (f.integrable ν) (integrable_const _)]
        simp
      _ ≤ ∫ x, |f x - f w| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ x, δ + u x ∂ν := by
        have hv : Integrable (fun x => |f x - f w|) ν := by
          rw [← funext ha]
          exact a.integrable ν
        apply integral_mono hv ((integrable_const δ).add (u.integrable ν))
        intro x
        change |f x - f w| ≤ δ + u x
        rw [hu]
        linarith [le_max_left (|f x - f w| - δ) (0 : ℝ)]
      _ = δ + ∫ x, u x ∂ν := by
        rw [integral_add (integrable_const _) (u.integrable ν)]
        simp
  rw [Real.dist_eq]
  change |(∫ x, f x ∂ν) - f w| < d
  change (logPartition μ g ε - logPartition μ f ε) / k < δ at hsmall
  have hδd : δ + δ = d := by dsimp [δ]; ring
  linarith

private lemma claimKL_of_mean {μ₀ : ℝ → Measure Ω} {I : Ω → ℝ≥0∞}
    (h : GoodLaplace μ₀ I) {f : Ω →ᵇ ℝ} {w : Ω} (hw : IsOpt f I w) (hwI : I w ≠ ∞)
    (hm : ClaimMean μ₀ f w) : ClaimKL μ₀ I f w := by
  change Tendsto (fun ε => ∫ x, f x ∂(gibbs (μ₀ ε) f ε)) (𝓝[>] 0) (𝓝 (f w)) at hm
  have h_lim : Tendsto (fun ε => (∫ x, f x ∂(gibbs (μ₀ ε) f ε)) - logPartition (μ₀ ε) f ε)
      (𝓝[>] 0) (𝓝 ((I w).toReal)) := by
    simpa only [sub_sub_cancel] using hm.sub (tendsto_logPartition h hw hwI)
  have h_enn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lim
  rw [ENNReal.ofReal_toReal hwI] at h_enn
  refine h_enn.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε)] with ε hε
  have := h.1 ε
  exact (scaled_kl_gibbs (μ₀ ε) f hε).symm

end Laplace

section TwoPoints

private noncomputable def scaledLogSumExp (a b ε : ℝ) : ℝ :=
  ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))

private lemma scaledLogSumExp_bounds (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    max a b ≤ scaledLogSumExp a b ε ∧
      scaledLogSumExp a b ε ≤ max a b + ε * Real.log 2 := by
  let F : ℝ → ℝ := fun x => Real.exp (x / ε)
  have hF : Monotone F := fun _ _ hab => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab hε.le)
  have h_lower : F (max a b) ≤ F a + F b := by
    rw [hF.map_max]
    exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  have h_upper : F a + F b ≤ 2 * F (max a b) := by
    linarith [hF (le_max_left a b), hF (le_max_right a b)]
  have hl := Real.log_le_log (Real.exp_pos _) h_lower
  have hu := Real.log_le_log (add_pos (Real.exp_pos _) (Real.exp_pos _)) h_upper
  dsimp only [F] at hl hu
  rw [Real.log_exp] at hl
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hu
  unfold scaledLogSumExp
  constructor
  · have h := mul_le_mul_of_nonneg_left hl hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at h
  · have h := mul_le_mul_of_nonneg_left hu hε.le
    rw [mul_add, mul_div_cancel₀ _ hε.ne'] at h
    simpa only [add_comm] using h

private lemma tendsto_scaledLogSumExp (a b : ℝ) :
    Tendsto (scaledLogSumExp a b) (𝓝[>] 0) (𝓝 (max a b)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h_hi : Tendsto (fun ε : ℝ => max a b + ε * Real.log 2) (𝓝[>] 0) (𝓝 (max a b)) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hid.mul_const (Real.log 2))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h_bounds : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      max a b ≤ scaledLogSumExp a b ε ∧ scaledLogSumExp a b ε ≤ max a b + ε * Real.log 2 :=
    hpos.mono fun _ hε => scaledLogSumExp_bounds a b hε
  exact tendsto_const_nhds.squeeze' h_hi (h_bounds.mono fun _ h => h.1) (h_bounds.mono fun _ h => h.2)

private def twoRate : Bool → ℝ≥0∞
  | false => 0
  | true => 1

private noncomputable def twoObservable : Bool →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun b => if b then 1 else 0) 1
    (fun b => by cases b <;> simp)

private noncomputable def twoWeight (ε : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / (1 + Real.exp (-1 / ε)), by
    constructor
    · positivity
    · exact (div_le_iff₀ (by positivity)).2 (by linarith [Real.exp_pos (-1 / ε)])⟩

/-- The mass at `true` divided by the mass at `false` is `exp (-1 / ε)`. -/
private noncomputable def twoMeasure (ε : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure false true (twoWeight ε)

private lemma two_scores (g : Bool →ᵇ ℝ) :
    score g twoRate false = (g false : EReal) ∧
      score g twoRate true = ((g true - 1 : ℝ) : EReal) := by
  constructor <;> simp [score, twoRate]

private lemma two_partition (g : Bool →ᵇ ℝ) (ε : ℝ) :
    (∫ x, Real.exp (g x / ε) ∂(twoMeasure ε)) =
      (Real.exp (g false / ε) + Real.exp ((g true - 1) / ε)) / (1 + Real.exp (-1 / ε)) := by
  rw [twoMeasure, ProbabilityTheory.integral_bernoulliMeasure]
  change 1 / (1 + Real.exp (-1 / ε)) * Real.exp (g false / ε) +
    (1 - 1 / (1 + Real.exp (-1 / ε))) * Real.exp (g true / ε) = _
  have he : Real.exp ((g true - 1) / ε) = Real.exp (g true / ε) * Real.exp (-1 / ε) := by
    rw [sub_eq_add_neg, add_div, Real.exp_add]
  rw [he]
  have hD : 1 + Real.exp (-1 / ε) ≠ 0 := by positivity
  field_simp [hD]
  ring

private lemma two_good : GoodLaplace twoMeasure twoRate := by
  refine ⟨fun ε => by unfold twoMeasure; infer_instance,
    (continuous_of_discreteTopology : Continuous twoRate).lowerSemicontinuous,
    fun _ => (Set.toFinite _).isCompact, ?_⟩
  intro g
  change Tendsto (fun ε => (logPartition (twoMeasure ε) g ε : EReal)) (𝓝[>] 0)
    (𝓝 (⨆ x, score g twoRate x))
  have h_sup : (⨆ x, score g twoRate x) = ((max (g false) (g true - 1) : ℝ) : EReal) := by
    rw [iSup_bool_eq, (two_scores g).1, (two_scores g).2]
    change max ((g true - 1 : ℝ) : EReal) (g false : EReal) = _
    rw [← EReal.coe_strictMono.monotone.map_max, max_comm]
  rw [h_sup]
  apply EReal.tendsto_coe.mpr
  have hlim := (tendsto_scaledLogSumExp (g false) (g true - 1)).sub (tendsto_scaledLogSumExp 0 (-1))
  rw [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards with ε
  simp only [scaledLogSumExp, logPartition, two_partition, zero_div, Real.exp_zero]
  rw [Real.log_div (by positivity) (by positivity)]
  ring

private lemma two_opt (w : Bool) : IsOpt twoObservable twoRate w := by
  have hs (x : Bool) : score twoObservable twoRate x = 0 := by
    cases x
    · simpa [twoObservable] using (two_scores twoObservable).1
    · simpa [twoObservable] using (two_scores twoObservable).2
  intro x
  change score twoObservable twoRate x ≤ score twoObservable twoRate w
  rw [hs, hs]

end TwoPoints

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_432194.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ _ μ₀ I h f
    constructor
    · intro hall x y hx hy
      exact tendsto_nhds_unique (hall x hx).1 (hall y hy).1
    · intro hconst w hw
      have hwI := opt_rate_ne_top h hw
      have hm := claimMean_of_constant h hw hwI (fun x hx => hconst x w hx hw)
      exact ⟨hm, claimKL_of_mean h hw hwI hm⟩
  · intro hall
    have hfalse := hall Bool twoMeasure twoRate two_good twoObservable false (two_opt false)
    have htrue := hall Bool twoMeasure twoRate two_good twoObservable true (two_opt true)
    have h_eq : twoObservable false = twoObservable true := tendsto_nhds_unique hfalse htrue
    norm_num [twoObservable] at h_eq
  · intro hall
    have hfalse := hall Bool twoMeasure twoRate two_good twoObservable false (two_opt false)
    have htrue := hall Bool twoMeasure twoRate two_good twoObservable true (two_opt true)
    have h_eq : twoRate false = twoRate true := tendsto_nhds_unique hfalse htrue
    norm_num [twoRate] at h_eq
