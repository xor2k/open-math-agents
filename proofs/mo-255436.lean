import OMAStatements.S_mo_255436

open OMA.S_mo_255436
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

private noncomputable abbrev phi : ℝ → ℝ := gaussianPDFReal 0 1

private lemma phi_eq (x : ℝ) :
    phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  simp only [phi, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have he : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * y ^ 2) (-x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul (-(1 / 2 : ℝ)) using 1 <;> first | rfl | (dsimp [id]; ring)
  rw [show phi = _ from funext phi_eq]
  convert he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1 <;>
    first | rfl | (dsimp; ring)

private lemma phi_decay (n : ℝ) :
    Tendsto (fun x : ℝ => x ^ n * phi x) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
  have hsmall := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num) n
  have h := hsmall.tendsto_zero_of_tendsto he
  simpa only [phi_eq, mul_left_comm, mul_zero] using
    h.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma gaussian_tail_moment (a : ℝ) :
    (∫ x in Ioi a, phi x * (x - a) ^ 2) =
      (1 + a ^ 2) * tail a - a * phi a := by
  have h0 : Integrable phi := integrable_gaussianPDFReal _ _
  have hpow (n : ℝ) (hn : -1 < n) :
      Integrable (fun x : ℝ => x ^ n * phi x) := by
    simpa only [phi_eq, mul_left_comm] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hn).const_mul
        (Real.sqrt (2 * Real.pi))⁻¹
  have h1 : Integrable (fun x : ℝ => x * phi x) := by
    simpa only [Real.rpow_one] using hpow 1 (by norm_num)
  have h2 : Integrable (fun x : ℝ => x ^ 2 * phi x) := by
    simpa only [Real.rpow_two] using hpow 2 (by norm_num)
  have hw : Integrable (fun x : ℝ => phi x * (x - a) ^ 2) := by
    refine ((h2.sub (h1.const_mul (2 * a))).add (h0.const_mul (a ^ 2))).congr
      (ae_of_all _ fun x => ?_)
    dsimp
    ring
  -- Subtracting the tail mass term leaves the derivative of (2a − x)φ(x).
  have hderiv (x : ℝ) : HasDerivAt (fun y => (2 * a - y) * phi y)
      (phi x * (x - a) ^ 2 - (1 + a ^ 2) * phi x) x := by
    convert (((hasDerivAt_id x).const_sub (2 * a)).mul (phi_deriv x)) using 1 <;> first | rfl | (dsimp [id]; ring)
  have hlim0 : Tendsto phi atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using phi_decay 0
  have hlim1 : Tendsto (fun x : ℝ => x * phi x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using phi_decay 1
  have hlim : Tendsto (fun x : ℝ => (2 * a - x) * phi x) atTop (𝓝 0) := by
    simpa only [sub_mul, mul_zero, sub_zero] using (hlim0.const_mul (2 * a)).sub hlim1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => hderiv x)
    (hw.sub (h0.const_mul (1 + a ^ 2))).integrableOn hlim
  rw [integral_sub hw.integrableOn (h0.const_mul (1 + a ^ 2)).integrableOn,
    integral_const_mul] at h
  have htail : tail a = ∫ x in Ioi a, phi x := by
    rw [tail, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x
  rw [htail]
  linarith

private lemma abs_clip_le_threshold (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |clip x t| ≤ t := by
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma abs_clip_le_input (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |clip x t| ≤ |x| := by
  apply abs_le.2
  constructor
  · exact (le_min (neg_abs_le x) ((neg_nonpos.mpr (abs_nonneg x)).trans ht)).trans
      (le_max_right _ _)
  · exact max_le ((neg_nonpos.mpr ht).trans (abs_nonneg x))
      ((min_le_left _ _).trans (le_abs_self x))

private lemma clip_scale (s x a : ℝ) (hs : 0 ≤ s) :
    clip (s * x) (s * a) = s * clip x a := by
  rw [clip, clip, mul_max_of_nonneg _ _ hs, mul_min_of_nonneg _ _ hs, mul_neg]

private lemma standard_clip_moment {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, (clip x a - x) ^ 2 ∂gaussianReal 0 1) =
      2 * ((1 + a ^ 2) * tail a - a * phi a) := by
  -- The two tails contribute equally by reflection.
  let g : ℝ → ℝ := (Ioi a).indicator (fun x => (x - a) ^ 2)
  have hg : Measurable g := ((measurable_id.sub_const a).pow_const 2).indicator measurableSet_Ioi
  have hX : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hshift : MemLp (fun x : ℝ => x - a) 2 (gaussianReal 0 1) :=
    hX.sub (memLp_const a)
  have hgi : Integrable g (gaussianReal 0 1) :=
    hshift.integrable_sq.integrableOn.integrable_indicator measurableSet_Ioi
  have hneg : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hgi' : Integrable g ((gaussianReal 0 1).map (fun x => -x)) := hneg.symm ▸ hgi
  have hsym : (∫ x, g (-x) ∂gaussianReal 0 1) = ∫ x, g x ∂gaussianReal 0 1 := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) (gaussianReal 0 1))
      hg.aestronglyMeasurable, hneg]
  have hsplit (x : ℝ) : (clip x a - x) ^ 2 = g x + g (-x) := by
    have han : -a ≤ a := by linarith
    by_cases hhi : a < x
    · have hnot : ¬ a < -x := by linarith
      simp only [clip, min_eq_right hhi.le, max_eq_right han, g, indicator,
        mem_Ioi, if_pos hhi, if_neg hnot, add_zero]
      ring
    · have hle : x ≤ a := le_of_not_gt hhi
      by_cases hlo : a < -x
      · have hx : x ≤ -a := by linarith
        simp only [clip, min_eq_left hle, max_eq_left hx, g, indicator,
          mem_Ioi, if_pos hlo, if_neg hhi, zero_add]
        ring
      · have hx : -a ≤ x := by linarith [le_of_not_gt hlo]
        simp only [clip, min_eq_left hle, max_eq_right hx, g, indicator, mem_Ioi,
          if_neg hhi, if_neg hlo, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have htail : (∫ x, g x ∂gaussianReal 0 1) = ∫ x in Ioi a, phi x * (x - a) ^ 2 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Ioi a <;> simp [g, hx, smul_eq_mul]
  have hgneg : Integrable (fun x => g (-x)) (gaussianReal 0 1) :=
    hgi'.comp_measurable (by fun_prop)
  simp_rw [hsplit]
  rw [integral_add hgi hgneg, hsym, htail,
    gaussian_tail_moment]
  ring

private lemma gaussian_clip_rms (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (∫ x, (clip x t - x) ^ 2 ∂gaussianReal 0 v) =
      clippingRMS (Real.sqrt (v : ℝ)) t := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, integral_dirac, clippingRMS, clip, ht, neg_nonpos.mpr ht]
  let s := Real.sqrt (v : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast pos_of_ne_zero hv)
  have hs_sq : s ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hmap : (gaussianReal 0 1).map (s * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hs_sq
  have hst : s * (t / s) = t := by field_simp
  have hscale (x : ℝ) : (clip (s * x) t - s * x) ^ 2 =
      s ^ 2 * (clip x (t / s) - x) ^ 2 := by
    conv_lhs => rw [← hst, clip_scale _ _ _ hs.le]
    ring
  change _ = clippingRMS s t
  rw [← hmap, integral_map (by fun_prop) (by unfold clip; fun_prop)]
  simp_rw [hscale]
  rw [integral_const_mul, standard_clip_moment (div_nonneg ht hs.le), clippingRMS,
    if_neg hs.ne']
  congr 1
  field_simp

private lemma abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  calc
    |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x * g x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g x))
    _ ≤ _ := by
      simp only [norm_mul, Real.sqrt_eq_rpow]
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
        Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hf)
        (by simpa only [ENNReal.ofReal_ofNat] using hg)
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma gaussian_second_moment (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

private lemma marginal_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hm : Measurable X) (hlaw : μ.map X = gaussianReal 0 v)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp X 2 μ ∧ (∫ x, X x ^ 2 ∂μ) = (v : ℝ) ∧
      Real.sqrt (∫ x, (clip (X x) t - X x) ^ 2 ∂μ) = clippingRMS (Real.sqrt (v : ℝ)) t := by
  have hmap (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ x, f (X x) ∂μ) = ∫ y, f y ∂gaussianReal 0 v := by
    rw [← hlaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hLp : MemLp id 2 (μ.map X) := hlaw.symm ▸ memLp_id_gaussianReal 2
  refine ⟨hLp.comp_of_map hm.aemeasurable, ?_, ?_⟩
  · rw [hmap (fun y => y ^ 2) (by fun_prop), gaussian_second_moment]
  · rw [hmap (fun y => (clip y t - y) ^ 2) (by unfold clip; fun_prop), gaussian_clip_rms v ht]

theorem OMA.solution : type_of% @OMA.S_mo_255436.main := by
  intro μ v₁ v₂ α t hprob ht hfst hsnd hα
  dsimp only
  constructor
  · have hbound : ∀ᵐ x ∂μ, ‖clip x.1 t * clip x.2 t‖ ≤ t ^ 2 := by
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, pow_two]
      exact mul_le_mul (abs_clip_le_threshold _ ht) (abs_clip_le_threshold _ ht)
        (abs_nonneg _) ht
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hbound
  · let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    let U : ℝ × ℝ → ℝ := fun x => clip (X x) t
    let V : ℝ × ℝ → ℝ := fun x => clip (Y x) t
    have hXmeas : Measurable X := measurable_fst
    have hYmeas : Measurable Y := measurable_snd
    obtain ⟨hX, hXvar, hXerr⟩ := marginal_moments hXmeas hfst ht
    obtain ⟨hY, hYvar, hYerr⟩ := marginal_moments hYmeas hsnd ht
    have hU : MemLp U 2 μ := hX.mono (by dsimp [U, clip]; fun_prop)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using abs_clip_le_input (X x) ht)
    have hV : MemLp V 2 μ := hY.mono (by dsimp [V, clip]; fun_prop)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using abs_clip_le_input (Y x) ht)
    have hUvar : Real.sqrt (∫ x, U x ^ 2 ∂μ) ≤ Real.sqrt (v₁ : ℝ) := by
      rw [← hXvar]
      apply Real.sqrt_le_sqrt
      apply integral_mono hU.integrable_sq hX.integrable_sq
      intro x
      exact sq_le_sq.mpr (abs_clip_le_input (X x) ht)
    have hp : Integrable (fun x => (U x - X x) * Y x) μ := (hU.sub hX).integrable_mul hY
    have hq : Integrable (fun x => U x * (V x - Y x)) μ := hU.integrable_mul (hV.sub hY)
    -- Expand the product difference into two terms, each with one clipping error.
    have hsplit :
        (∫ x, U x * V x ∂μ) - α =
          (∫ x, (U x - X x) * Y x ∂μ) + ∫ x, U x * (V x - Y x) ∂μ := by
      change (∫ x, X x * Y x ∂μ) = α at hα
      have hUV : Integrable (fun x => U x * V x) μ := hU.integrable_mul hV
      have hXY : Integrable (fun x => X x * Y x) μ := hX.integrable_mul hY
      rw [← hα, ← integral_sub hUV hXY, ← integral_add hp hq]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hp_bound := abs_integral_mul_le (hU.sub hX) hY
    have hq_bound := abs_integral_mul_le hU (hV.sub hY)
    change |∫ x, (U x - X x) * Y x ∂μ| ≤
      Real.sqrt (∫ x, (U x - X x) ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) at hp_bound
    change |∫ x, U x * (V x - Y x) ∂μ| ≤
      Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, (V x - Y x) ^ 2 ∂μ) at hq_bound
    change |(∫ x, U x * V x ∂μ) - α| ≤ _
    rw [hsplit]
    calc
      _ ≤ |∫ x, (U x - X x) * Y x ∂μ| + |∫ x, U x * (V x - Y x) ∂μ| :=
        abs_add_le _ _
      _ ≤ Real.sqrt (∫ x, (U x - X x) ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) +
          Real.sqrt (v₁ : ℝ) * Real.sqrt (∫ x, (V x - Y x) ^ 2 ∂μ) :=
        add_le_add hp_bound (hq_bound.trans (mul_le_mul_of_nonneg_right hUvar (Real.sqrt_nonneg _)))
      _ = _ := by
        change Real.sqrt (∫ x, (clip (X x) t - X x) ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) +
          Real.sqrt (v₁ : ℝ) * Real.sqrt (∫ x, (clip (Y x) t - Y x) ^ 2 ∂μ) = _
        rw [hXerr, hYvar, hYerr, mul_comm (clippingRMS _ _) (Real.sqrt _)]
