import OMAStatements.S_mo_130352
open OMA.S_mo_130352
open MeasureTheory Set Real ENNReal

noncomputable def moMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

noncomputable def moShift (w u : ℝ) : ℝ :=
  max 0 (w + Real.log ((1 - u) / u))

lemma moShift_nonneg (w u : ℝ) : 0 ≤ moShift w u :=
  le_max_left _ _

lemma moShift_measurable (w : ℝ) : Measurable (moShift w) := by
  unfold moShift
  fun_prop

lemma moShift_tail (w t : ℝ) (ht : 0 < t) :
    moMeasure {u | t < moShift w u} = ENNReal.ofReal (1 / (1 + Real.exp (t - w))) := by
  have hd : 0 < 1 + Real.exp (t - w) := by positivity
  have h₁ : 1 / (1 + Real.exp (t - w)) < 1 :=
    (div_lt_iff₀ hd).2 (by simp; positivity)
  have he (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      t < moShift w u ↔ u < 1 / (1 + Real.exp (t - w)) := by
    rw [moShift, lt_max_iff, or_iff_right (not_lt.mpr ht.le)]
    calc
      t < w + Real.log ((1 - u) / u) ↔ t - w < Real.log ((1 - u) / u) := by
        constructor <;> intro h <;> linarith
      _ ↔ Real.exp (t - w) < (1 - u) / u := Real.lt_log_iff_exp_lt (by positivity)
      _ ↔ u < 1 / (1 + Real.exp (t - w)) := by
        rw [lt_div_iff₀ hu, lt_div_iff₀ hd]
        constructor <;> intro h <;> nlinarith
  have hs : {u | t < moShift w u} ∩ Ioo (0 : ℝ) 1 =
      Ioo 0 (1 / (1 + Real.exp (t - w))) := by
    ext u
    constructor
    · rintro ⟨hu, h₀, h₁'⟩
      exact ⟨h₀, (he u h₀ h₁').mp hu⟩
    · rintro ⟨h₀, hu⟩
      have h₁' := hu.trans h₁
      exact ⟨(he u h₀ h₁').mpr hu, h₀, h₁'⟩
  rw [moMeasure, Measure.restrict_apply (measurableSet_lt measurable_const (moShift_measurable w)),
    hs, Real.volume_Ioo, sub_zero]

lemma moIntegrable {p : ℝ} (hp : 1 ≤ p) (w : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) / (1 + Real.exp (t - w))) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (p - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hm : Measurable (fun t : ℝ => t ^ (p - 1) / (1 + Real.exp (t - w))) := by
    fun_prop
  refine (h.const_mul (Real.exp w)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht₀ : 0 ≤ t := (show 0 < t from ht).le
  have hd : 0 < 1 + Real.exp (t - w) := by positivity
  have hprod : Real.exp (w - t) * Real.exp (t - w) = 1 := by
    rw [← Real.exp_add, show w - t + (t - w) = 0 by ring, Real.exp_zero]
  have hb : 1 / (1 + Real.exp (t - w)) ≤ Real.exp (w - t) := by
    apply (div_le_iff₀ hd).2
    rw [mul_add, mul_one, hprod]
    linarith [Real.exp_pos (w - t)]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht₀ _) hd.le)]
  calc
    t ^ (p - 1) / (1 + Real.exp (t - w)) =
        t ^ (p - 1) * (1 / (1 + Real.exp (t - w))) := by ring
    _ ≤ t ^ (p - 1) * Real.exp (w - t) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht₀ _)
    _ = Real.exp w * (Real.exp (-t) * t ^ (p - 1)) := by
      rw [show w - t = w + -t by ring, Real.exp_add]
      ring

lemma moPolylog_nonneg {p : ℝ} (hp : 0 < p) (w : ℝ) :
    0 ≤ negPolylogExp p w := by
  unfold negPolylogExp
  refine div_nonneg (integral_nonneg_of_ae ?_) (Real.Gamma_pos_of_pos hp).le
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact div_nonneg (Real.rpow_nonneg (show 0 < t from ht).le _) (by positivity)

lemma moShift_norm {p : ℝ} (hp : 1 ≤ p) (w : ℝ) :
    eLpNorm (moShift w) (ENNReal.ofReal p) moMeasure =
      ENNReal.ofReal ((p * Real.Gamma p) ^ (1 / p) * negPolylogExp p w ^ (1 / p)) := by
  have hp₀ : 0 < p := by linarith
  have hg : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp₀
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp₀))
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le]
  simp_rw [Real.enorm_eq_ofReal (moShift_nonneg w _), ENNReal.ofReal_rpow_of_nonneg
    (moShift_nonneg w _) hp₀.le]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul moMeasure
    (Filter.Eventually.of_forall (moShift_nonneg w)) (moShift_measurable w).aemeasurable hp₀]
  have h₁ : (∫⁻ t in Ioi (0 : ℝ), moMeasure {u | t < moShift w u} *
        ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1) / (1 + Real.exp (t - w))) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [moShift_tail w t ht, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t ^ (p - 1) / (1 + Real.exp (t - w))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact div_nonneg (Real.rpow_nonneg (show 0 < t from ht).le _) (by positivity)
  rw [h₁, ← ofReal_integral_eq_lintegral_ofReal (moIntegrable hp w) hn,
    ← ENNReal.ofReal_mul hp₀.le]
  have h₂ : (∫ t in Ioi (0 : ℝ), t ^ (p - 1) / (1 + Real.exp (t - w))) =
      Real.Gamma p * negPolylogExp p w := by
    rw [negPolylogExp]
    field_simp
  rw [h₂, ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (mul_nonneg hp₀.le hg.le) (moPolylog_nonneg hp₀ w)) (by positivity),
    Real.mul_rpow (mul_nonneg hp₀.le hg.le) (moPolylog_nonneg hp₀ w)]

lemma moShift_combo (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u : ℝ) :
    moShift (a * x + b * y) u ≤ a * moShift x u + b * moShift y u := by
  apply max_le
  · exact add_nonneg (mul_nonneg ha (moShift_nonneg x u)) (mul_nonneg hb (moShift_nonneg y u))
  · let z := Real.log ((1 - u) / u)
    change a * x + b * y + z ≤ a * moShift x u + b * moShift y u
    have hz : a * (x + z) + b * (y + z) = a * x + b * y + z := by
      calc
        _ = a * x + b * y + (a + b) * z := by ring
        _ = _ := by rw [hab, one_mul]
    rw [← hz]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (x + z)) ha)
      (mul_le_mul_of_nonneg_left (le_max_right 0 (y + z)) hb)

theorem OMA.solution : type_of% @OMA.S_mo_130352.main := by
  intro p hp
  have hp₀ : 0 < p := by linarith
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let q := ENNReal.ofReal p
  let c := (p * Real.Gamma p) ^ (1 / p)
  let F := fun w : ℝ => negPolylogExp p w ^ (1 / p)
  have hc : 0 < c := Real.rpow_pos_of_pos (mul_pos hp₀ (Real.Gamma_pos_of_pos hp₀)) _
  have hF (w : ℝ) : 0 ≤ F w := Real.rpow_nonneg (moPolylog_nonneg hp₀ w) _
  have hN (w : ℝ) : eLpNorm (moShift w) q moMeasure = ENNReal.ofReal (c * F w) :=
    moShift_norm hp w
  have hm (r w : ℝ) : AEStronglyMeasurable (r • moShift w) moMeasure := by
    have h : Measurable (fun u => r * moShift w u) :=
      measurable_const.mul (moShift_measurable w)
    exact h.aestronglyMeasurable
  have hle : eLpNorm (moShift (a * x + b * y)) q moMeasure ≤
      ‖a‖ₑ * eLpNorm (moShift x) q moMeasure + ‖b‖ₑ * eLpNorm (moShift y) q moMeasure := by
    calc
      _ ≤ eLpNorm (a • moShift x + b • moShift y) q moMeasure := by
        apply eLpNorm_mono_ae_real
        filter_upwards with u
        simpa [Real.norm_eq_abs, abs_of_nonneg (moShift_nonneg (a * x + b * y) u),
          Pi.add_apply, Pi.smul_apply, smul_eq_mul] using moShift_combo x y a b ha hb hab u
      _ ≤ _ := by
        simpa only [eLpNorm_const_smul] using
          eLpNorm_add_le (hm a x) (hm b y) (ENNReal.one_le_ofReal.mpr hp : 1 ≤ q)
  rw [hN, hN, hN, Real.enorm_eq_ofReal ha, Real.enorm_eq_ofReal hb,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
      (mul_nonneg ha (mul_nonneg hc.le (hF x))) (mul_nonneg hb (mul_nonneg hc.le (hF y)))] at hle
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (hF _)),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg ha (mul_nonneg hc.le (hF x)))
      (mul_nonneg hb (mul_nonneg hc.le (hF y))))] at hr
  apply le_of_mul_le_mul_left _ hc
  change c * F (a * x + b * y) ≤ c * (a * F x + b * F y)
  calc
    _ ≤ a * (c * F x) + b * (c * F y) := hr
    _ = _ := by ring
