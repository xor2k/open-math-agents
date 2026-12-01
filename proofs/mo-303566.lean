import OMAStatements.S_mo_303566

open MeasureTheory Set Metric
open scoped ENNReal

namespace SobolevMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

private noncomputable abbrev dimension (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℕ :=
  Module.finrank ℝ E

private theorem polar (F : E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, F y ∂μ) =
      ∫⁻ θ, (∫⁻ t : Ioi (0 : ℝ), ENNReal.ofReal ((t : ℝ) ^ (dimension E - 1)) *
        F ((t : ℝ) • (θ : E)) ∂(volume.comap Subtype.val)) ∂μ.toSphere := by
  let e := homeomorphUnitSphereProd E
  let f : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun z ↦ F (e.symm z : E)
  have hf : Measurable f := hF.comp (measurable_subtype_coe.comp e.symm.measurable)
  calc
    (∫⁻ y, F y ∂μ) = ∫⁻ y : ({(0 : E)}ᶜ : Set E), F (y : E) ∂μ.comap Subtype.val := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ z, f z ∂μ.toSphere.prod (Measure.volumeIoiPow (dimension E - 1)) := by
      rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        e.measurableEmbedding f]
      change _ = ∫⁻ y, F (e.symm (e y) : E) ∂μ.comap Subtype.val
      simp only [e.symm_apply_apply]
    _ = _ := by
      rw [lintegral_prod _ hf.aemeasurable]
      apply lintegral_congr
      intro θ
      have hfθ : Measurable (fun t ↦ f (θ, t)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hfθ]
      rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem ray {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : Bornology.IsBounded (tsupport u)) (x : E) (θ : sphere (0 : E) 1) :
    ENNReal.ofReal |u x| ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖fderiv ℝ u (x + t • (θ : E))‖ := by
  obtain ⟨R, hR⟩ := hs.subset_ball x
  let T := max R 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hθ : ‖(θ : E)‖ = 1 := by
    have h := θ.property
    simpa only [mem_sphere, dist_zero_right] using h
  have hz : u (x + T • (θ : E)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have := hR ht
    simp [mem_ball, dist_eq_norm, norm_smul, hθ, abs_of_nonneg hT.le,
      not_lt.mpr (le_max_left R 1), T] at this
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • (θ : E)) (θ : E)
  let G : ℝ → ℝ := fun t ↦ ‖fderiv ℝ u (x + t • (θ : E))‖
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hG : Continuous G := by dsimp [G]; fun_prop
  have heq : (∫ t in (0 : ℝ)..T, g t) = -u x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ x + t • (θ : E) |> u)
      (fun t _ ↦ ?_) (hg.intervalIntegrable _ _), hz]
    · simp
    · simpa [g, Function.comp_def] using
        ((hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id t).smul_const (θ : E)).const_add x))
  have hle : |u x| ≤ ∫ t in (0 : ℝ)..T, G t := by
    calc
      _ = ‖∫ t in (0 : ℝ)..T, g t‖ := by rw [heq, norm_neg, Real.norm_eq_abs]
      _ ≤ ∫ t in (0 : ℝ)..T, ‖g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT.le
      _ ≤ _ := intervalIntegral.integral_mono_on hT.le
        (hg.norm.intervalIntegrable _ _) (hG.intervalIntegrable _ _) (fun t _ ↦ by
          simpa [g, G, hθ] using
            (fderiv ℝ u (x + t • (θ : E))).le_opNorm (θ : E))
  apply (ENNReal.ofReal_le_ofReal hle).trans
  rw [intervalIntegral.integral_of_le hT.le,
    ofReal_integral_eq_lintegral_ofReal (hG.intervalIntegrable 0 T).1
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact lintegral_mono_set (fun _ ht ↦ ht.1)

/-- Integrating the fundamental theorem of calculus over directions gives the kernel
with radial weight `‖y - x‖ ^ (1 - d)`. -/
private theorem representation {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : Bornology.IsBounded (tsupport u)) (x : E) :
    ENNReal.ofReal |u x| * μ.toSphere univ ≤
      ∫⁻ y, (ENNReal.ofReal ‖y - x‖) ^ (-(↑(dimension E - 1) : ℝ)) *
        ENNReal.ofReal ‖fderiv ℝ u y‖ ∂μ := by
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  let F : E → ℝ≥0∞ := fun y ↦ (ENNReal.ofReal ‖y‖) ^ (-(↑(dimension E - 1) : ℝ)) *
    ENNReal.ofReal ‖fderiv ℝ u (x + y)‖
  have hF : Measurable F := by dsimp [F]; fun_prop
  have ht := (measurePreserving_sub_right μ x).lintegral_comp_emb
    (Homeomorph.subRight x).measurableEmbedding F
  have heq : (∫⁻ y, F y ∂μ) = ∫⁻ y,
      (ENNReal.ofReal ‖y - x‖) ^ (-(↑(dimension E - 1) : ℝ)) *
        ENNReal.ofReal ‖fderiv ℝ u y‖ ∂μ := by
    rw [← ht]
    apply lintegral_congr
    intro y
    simp [F, add_sub_cancel]
  rw [← heq, polar μ F hF, ← lintegral_const]
  apply lintegral_mono
  intro θ
  refine (ray hu hs x θ).trans_eq ?_
  rw [← lintegral_subtype_comap measurableSet_Ioi]
  apply lintegral_congr
  intro t
  have ht0 : 0 < (t : ℝ) := t.property
  have hθ : ‖(θ : E)‖ = 1 := by
    have h := θ.property
    simpa only [mem_sphere, dist_zero_right] using h
  simp only [F, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hθ, mul_one]
  rw [← mul_assoc, ← Real.rpow_natCast,
    ← ENNReal.ofReal_rpow_of_pos ht0,
    ← ENNReal.rpow_add _ _ (by simp [ht0]) ENNReal.ofReal_ne_top]
  simp

private theorem kernel_ball {a R : ℝ} (hd : 0 < (dimension E)) (ha : a < (dimension E)) (hR : 0 < R) :
    (∫⁻ y in ball (0 : E) R, (ENNReal.ofReal ‖y‖) ^ (-a) ∂μ) =
      μ.toSphere univ * ENNReal.ofReal (R ^ ((dimension E : ℝ) - a) / ((dimension E : ℝ) - a)) := by
  let f : E → ℝ≥0∞ := fun y ↦ (ENNReal.ofReal ‖y‖) ^ (-a)
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [← lintegral_indicator measurableSet_ball, polar μ _ (hf.indicator measurableSet_ball)]
  have he : (↑(dimension E - 1) : ℝ) = (dimension E : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub hd
  let b : ℝ := (dimension E : ℝ) - a - 1
  have hb : -1 < b := by dsimp [b]; linarith
  have hb' : b + 1 = (dimension E : ℝ) - a := by dsimp [b]; ring
  have hi : (∫⁻ t in Ioo (0 : ℝ) R, ENNReal.ofReal (t ^ b)) =
      ENNReal.ofReal (R ^ ((dimension E : ℝ) - a) / ((dimension E : ℝ) - a)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hb).1,
      ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl hb), hb',
      Real.zero_rpow (by linarith : (dimension E : ℝ) - a ≠ 0), sub_zero]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hθ (θ : sphere (0 : E) 1) : ‖(θ : E)‖ = 1 := by
    have h := θ.property
    simpa only [mem_sphere, dist_zero_right] using h
  trans ∫⁻ _ : sphere (0 : E) 1,
      ENNReal.ofReal (R ^ ((dimension E : ℝ) - a) / ((dimension E : ℝ) - a)) ∂μ.toSphere
  · apply lintegral_congr
    intro θ
    rw [← hi]
    have hr : (volume.restrict (Ioi (0 : ℝ))).restrict (Iio R) =
        volume.restrict (Ioo 0 R) := by
      rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    rw [← hr, ← lintegral_indicator measurableSet_Iio, ← lintegral_subtype_comap measurableSet_Ioi]
    apply lintegral_congr
    intro t
    have ht : 0 < (t : ℝ) := t.property
    by_cases htr : (t : ℝ) < R
    · have hmem : (t : ℝ) • (θ : E) ∈ ball (0 : E) R := by
        simpa [mem_ball, dist_zero_right, norm_smul, abs_of_pos ht, hθ] using htr
      have ht' : (t : ℝ) ∈ Iio R := htr
      rw [indicator_of_mem hmem, indicator_of_mem ht']
      simp only [f, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hθ, mul_one]
      rw [← Real.rpow_natCast, ← ENNReal.ofReal_rpow_of_pos ht,
        ← ENNReal.rpow_add _ _ (by simp [ht]) ENNReal.ofReal_ne_top,
        ENNReal.ofReal_rpow_of_pos ht]
      congr 2
      rw [he]
      dsimp [b]
      ring
    · have hmem : (t : ℝ) • (θ : E) ∉ ball (0 : E) R := by
        simpa [mem_ball, dist_zero_right, norm_smul, abs_of_pos ht, hθ] using htr
      have ht' : (t : ℝ) ∉ Iio R := htr
      rw [indicator_of_notMem hmem, indicator_of_notMem ht', mul_zero]
  · rw [lintegral_const, mul_comm]

/-- Split the domain at the radius whose `d`th power equals its measure. -/
private theorem kernel_bound {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hm₀ : μ Ω ≠ 0) (hmTop : μ Ω ≠ ∞) {a : ℝ} (hd : 0 < (dimension E)) (ha₀ : 0 ≤ a)
    (ha : a < (dimension E)) (x : E) :
    (∫⁻ y in Ω, (ENNReal.ofReal ‖y - x‖) ^ (-a) ∂μ) ≤
      (μ.toSphere univ / ENNReal.ofReal ((dimension E : ℝ) - a) + 1) *
        (μ Ω) ^ (1 - a / (dimension E)) := by
  let m := (μ Ω).toReal
  have hm : 0 < m := ENNReal.toReal_pos hm₀ hmTop
  let R := m ^ (1 / (dimension E : ℝ))
  have hR : 0 < R := Real.rpow_pos_of_pos hm _
  have hd' : 0 < (dimension E : ℝ) := by exact_mod_cast hd
  have hb : 0 < (dimension E : ℝ) - a := sub_pos.mpr ha
  have hm' : ENNReal.ofReal m = μ Ω := ENNReal.ofReal_toReal hmTop
  have hpow : ENNReal.ofReal (R ^ ((dimension E : ℝ) - a)) =
      (μ Ω) ^ (1 - a / (dimension E)) := by
    rw [← hm', ENNReal.ofReal_rpow_of_pos hm]
    dsimp [R]
    rw [← Real.rpow_mul hm.le]
    congr 2
    field_simp
  have hout : (ENNReal.ofReal R) ^ (-a) * μ Ω =
      (μ Ω) ^ (1 - a / (dimension E)) := by
    rw [← hm', ENNReal.ofReal_rpow_of_pos hR, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ENNReal.ofReal_rpow_of_pos hm]
    congr 1
    calc
      R ^ (-a) * m = m ^ ((1 / (dimension E : ℝ)) * (-a)) * m ^ (1 : ℝ) := by
        rw [Real.rpow_one, Real.rpow_mul hm.le]
      _ = m ^ (1 - a / (dimension E)) := by
        rw [← Real.rpow_add hm]
        congr 1
        ring
  let K : E → ℝ≥0∞ := fun y ↦ (ENNReal.ofReal ‖y - x‖) ^ (-a)
  let B := ball x R
  have hB : MeasurableSet B := measurableSet_ball
  have hKB : (∫⁻ y in B, K y ∂μ) =
      μ.toSphere univ * ENNReal.ofReal (R ^ ((dimension E : ℝ) - a) / ((dimension E : ℝ) - a)) := by
    let f : E → ℝ≥0∞ := fun y ↦ (ball (0 : E) R).indicator
      (fun z ↦ (ENNReal.ofReal ‖z‖) ^ (-a)) y
    rw [← lintegral_indicator hB, ← kernel_ball μ hd ha hR,
      ← lintegral_indicator measurableSet_ball,
      ← (measurePreserving_sub_right μ x).lintegral_comp_emb
        (Homeomorph.subRight x).measurableEmbedding f]
    apply lintegral_congr
    intro y
    have H : y ∈ B ↔ y - x ∈ ball (0 : E) R := by
      simp [B, mem_ball, dist_eq_norm]
    by_cases h : y ∈ B
    · rw [indicator_of_mem h]
      simp only [f, indicator_of_mem (H.mp h), K]
    · rw [indicator_of_notMem h]
      simp only [f, indicator_of_notMem (mt H.mpr h)]
  have hfar : (∫⁻ y in Ω \ B, K y ∂μ) ≤ (ENNReal.ofReal R) ^ (-a) * μ Ω := by
    calc
      _ ≤ ∫⁻ _ in Ω \ B, (ENNReal.ofReal R) ^ (-a) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hΩ.diff hB)] with y hy
        have hdist : R ≤ ‖y - x‖ := by
          simpa [B, mem_ball, dist_eq_norm, not_lt] using hy.2
        simp only [K, ENNReal.rpow_neg]
        exact ENNReal.inv_le_inv.mpr
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist) ha₀)
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_right (measure_mono (μ := μ) (sdiff_subset : Ω \ B ⊆ Ω)) _
  change (∫⁻ y in Ω, K y ∂μ) ≤ _
  rw [← inter_union_sdiff Ω B, lintegral_union (hΩ.diff hB)
    (disjoint_sdiff_right.mono_left inter_subset_right)]
  calc
    _ ≤ (∫⁻ y in B, K y ∂μ) + (ENNReal.ofReal R) ^ (-a) * μ Ω :=
      add_le_add (lintegral_mono_set inter_subset_right) hfar
    _ = _ := by
      rw [inter_union_sdiff, hKB, hout, ENNReal.ofReal_div_of_pos hb, hpow, add_mul, one_mul]
      simp only [div_eq_mul_inv]
      ac_rfl

private theorem weighted_holder {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∫⁻ y, f y ^ t * g y ^ (1 - t) ∂ν) ≤
      (∫⁻ y, f y ∂ν) ^ t * (∫⁻ y, g y ∂ν) ^ (1 - t) := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · simp
  rcases ht₁.eq_or_lt with rfl | ht₁
  · simp
  have hc : t⁻¹.HolderConjugate (1 - t)⁻¹ := by
    refine Real.holderConjugate_iff.mpr ⟨?_, by simp⟩
    rwa [one_lt_inv₀ ht₀]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc
    (f := fun y ↦ f y ^ t) (g := fun y ↦ g y ^ (1 - t))
    (hf.pow_const _).aemeasurable (hg.pow_const _).aemeasurable
  simpa only [Pi.mul_apply, one_div, inv_inv, ENNReal.rpow_rpow_inv ht₀.ne',
    ENNReal.rpow_rpow_inv (sub_pos.mpr ht₁).ne'] using h

/-- Two applications of Hölder and Fubini bound the operator by the row and
column integrals of the kernel raised to `r`. -/
private theorem moment_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {F U : X → ℝ≥0∞} (hF : Measurable F) {A : ℝ≥0∞} {p q r : ℝ}
    (hp : 1 ≤ p) (hq : p < q) (hr : 0 < r)
    (hexp : 1 / r = 1 - 1 / p + 1 / q)
    (hrow : ∀ x, (∫⁻ y, K x y ^ r ∂ν) ≤ A)
    (hcol : ∀ y, (∫⁻ x, K x y ^ r ∂ν) ≤ A)
    (hU : ∀ x, U x ≤ ∫⁻ y, K x y * F y ∂ν) :
    (∫⁻ x, U x ^ q ∂ν) ^ (1 / q) ≤ A ^ (1 / r) * (∫⁻ y, F y ^ p ∂ν) ^ (1 / p) := by
  let B := ∫⁻ y, F y ^ p ∂ν
  let H := fun x ↦ ∫⁻ y, K x y ^ r * F y ^ p ∂ν
  let α := 1 - 1 / p
  let β := 1 / p - 1 / q
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := hp₀.trans hq
  have hα : 0 ≤ α := sub_nonneg.mpr (by rwa [div_le_one hp₀])
  have hα₁ : α ≤ 1 := by dsimp [α]; linarith [one_div_pos.mpr hp₀]
  have hβ : 0 ≤ β := sub_nonneg.mpr (one_div_le_one_div_of_le hp₀ hq.le)
  have ht₀ : 0 ≤ p / q := by positivity
  have ht₁ : p / q ≤ 1 := (div_le_one hq₀).mpr hq.le
  have hqinv : 0 ≤ 1 / q := by positivity
  have hpinv : 0 ≤ 1 / p := by positivity
  have hcross : p / q * (1 / p) = 1 / q := by field_simp
  have hrest : (1 - p / q) * (1 / p) = β := by
    dsimp [β]; field_simp
  have hpoint (x : X) : U x ≤ (A ^ α * B ^ β) * H x ^ (1 / q) := by
    have hk : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
    have hsplit (y : X) :
        (K x y ^ r) ^ α * ((K x y ^ r * F y ^ p) ^ (p / q) *
          (F y ^ p) ^ (1 - p / q)) ^ (1 / p) = K x y * F y := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht₀, mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ ht₀ (sub_nonneg.mpr ht₁)]
      have ht : p / q + (1 - p / q) = 1 := by ring
      rw [ht, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hpinv,
        ← ENNReal.rpow_mul (K x y ^ r), hcross, ← ENNReal.rpow_mul (F y),
        mul_one_div_cancel hp₀.ne', ENNReal.rpow_one, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ hα hqinv, ← ENNReal.rpow_mul]
      have he : r * (α + 1 / q) = 1 := by
        change r * (1 - 1 / p + 1 / q) = 1
        rw [← hexp, mul_one_div_cancel hr.ne']
      rw [he, ENNReal.rpow_one]
    have hα' : 1 - α = 1 / p := by dsimp [α]; ring
    have h₁ := weighted_holder ν (hk.pow_const r)
      (((hk.pow_const r).mul (hF.pow_const p)).pow_const (p / q) |>.mul
        ((hF.pow_const p).pow_const (1 - p / q))) hα hα₁
    simp only [hα', Pi.mul_apply, hsplit] at h₁
    have h₂ := weighted_holder ν ((hk.pow_const r).mul (hF.pow_const p))
      (hF.pow_const p) ht₀ ht₁
    refine (hU x).trans (h₁.trans ?_)
    calc
      _ ≤ A ^ α * (H x ^ (p / q) * B ^ (1 - p / q)) ^ (1 / p) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (hrow x) hα) (ENNReal.rpow_le_rpow h₂ hpinv)
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpinv, ← ENNReal.rpow_mul, hcross,
          ← ENNReal.rpow_mul, hrest]
        ac_rfl
  have hH : (∫⁻ x, H x ∂ν) ≤ A * B := by
    have hmeas : Measurable (Function.uncurry (fun x y ↦ K x y ^ r * F y ^ p)) :=
      (hK.pow_const r).mul ((hF.comp measurable_snd).pow_const p)
    dsimp [H]
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc
      _ = ∫⁻ y, (∫⁻ x, K x y ^ r ∂ν) * F y ^ p ∂ν := by
        apply lintegral_congr
        intro y
        exact lintegral_mul_const _ ((hK.comp (measurable_id.prodMk measurable_const)).pow_const _)
      _ ≤ ∫⁻ y, A * F y ^ p ∂ν :=
        lintegral_mono fun y ↦ mul_le_mul_left (hcol y) _
      _ = A * B := lintegral_const_mul _ (hF.pow_const _)
  let D := A ^ α * B ^ β
  have hpow (x : X) : U x ^ q ≤ D ^ q * H x := by
    have h := ENNReal.rpow_le_rpow (hpoint x) hq₀.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq₀.ne', ENNReal.rpow_one] at h
  have hmeasH : Measurable H :=
    Measurable.lintegral_prod_right (f := fun x y ↦ K x y ^ r * F y ^ p)
      ((hK.pow_const r).mul ((hF.comp measurable_snd).pow_const p))
  have hI : (∫⁻ x, U x ^ q ∂ν) ≤ D ^ q * (A * B) := by
    refine (lintegral_mono hpow).trans ?_
    rw [lintegral_const_mul _ hmeasH]
    exact mul_le_mul_right hH _
  calc
    _ ≤ (D ^ q * (A * B)) ^ (1 / q) := ENNReal.rpow_le_rpow hI hqinv
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqinv, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq₀.ne', ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hqinv]
      dsimp [D]
      rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hα hqinv,
        ← ENNReal.rpow_add_of_nonneg _ _ hβ hqinv]
      congr 2
      · exact hexp.symm
      · dsimp [β]; ring

private theorem lower_moment {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {U : X → ℝ≥0∞} (hU : Measurable U) {q Q : ℝ} (hq : 0 < q) (hQ : q ≤ Q) :
    (∫⁻ x, U x ^ q ∂ν) ^ (1 / q) ≤
      (∫⁻ x, U x ^ Q ∂ν) ^ (1 / Q) * (ν univ) ^ (1 / q - 1 / Q) := by
  have hQ₀ : 0 < Q := hq.trans_le hQ
  have h := weighted_holder ν (hU.pow_const Q) (measurable_const (a := (1 : ℝ≥0∞)))
    (t := q / Q) (by positivity) ((div_le_one hQ₀).mpr hQ)
  have he : Q * (q / Q) = q := by field_simp
  have h₁ : q / Q * (1 / q) = 1 / Q := by field_simp
  have h₂ : (1 - q / Q) * (1 / q) = 1 / q - 1 / Q := by field_simp
  simp only [← ENNReal.rpow_mul, he, ENNReal.one_rpow, mul_one, lintegral_one] at h
  have hh := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / q)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, h₁,
    ← ENNReal.rpow_mul, h₂] at hh

private theorem growth {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    (Q α : ℝ) (hQ : Q = p * q) (hα : α = 1 - 1 / p) :
    Q ^ (α + 1 / Q) ≤ Real.exp 1 * p * q ^ α := by
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hα₁ : α ≤ 1 := by rw [hα]; linarith [one_div_pos.mpr hp₀]
  have hroot : Q ^ (1 / Q) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hQ₀, Real.exp_le_exp, mul_one_div, div_le_iff₀ hQ₀]
    linarith [Real.log_le_sub_one_of_pos hQ₀]
  have hpα : p ^ α ≤ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le hp hα₁
  rw [Real.rpow_add hQ₀, hQ, Real.mul_rpow hp₀.le (zero_lt_one.trans hq).le] at ⊢
  rw [hQ] at hroot
  calc
    _ ≤ (p * q ^ α) * Real.exp 1 := by gcongr
    _ = _ := by ring

/-- The critical Sobolev moment estimate for a finite-dimensional normed space. -/
private theorem estimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ Ω : Set E, IsOpen Ω → Bornology.IsBounded Ω →
        ∀ q : ℝ, 1 < q → ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
          tsupport u ⊆ Ω →
          (∫ x in Ω, |u x| ^ q ∂μ) ^ (1 / q) ≤
            C * (μ Ω).toReal ^ (1 / q) * q ^ (1 - 1 / (dimension E : ℝ)) *
              (∫ x in Ω, ‖fderiv ℝ u x‖ ^ (dimension E : ℝ) ∂μ) ^ (1 / (dimension E : ℝ)) := by
  let S := μ.toSphere univ
  have hS₀ : S ≠ 0 := Measure.measure_univ_ne_zero.mpr μ.toSphere_ne_zero
  have hSTop : S ≠ ∞ := measure_ne_top _ _
  have hS : 0 < S.toReal := ENNReal.toReal_pos hS₀ hSTop
  let p : ℝ := (dimension E)
  have hd : 0 < (dimension E) := Module.finrank_pos
  have hp : 1 ≤ p := by
    change (1 : ℝ) ≤ (dimension E : ℝ)
    exact_mod_cast (show 1 ≤ (dimension E) from hd)
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let C := (S.toReal + 1) * Real.exp 1 * p / S.toReal
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω ho hb q hq u hu hs hsu
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · have hq₀ : 0 < q := zero_lt_one.trans hq
    simp [Real.zero_rpow (inv_ne_zero hq₀.ne')]
  have hm₀ : μ Ω ≠ 0 := (ho.measure_pos μ hne).ne'
  have hmTop : μ Ω ≠ ∞ := hb.measure_lt_top.ne
  let Q : ℝ := p * q
  let α : ℝ := 1 - 1 / p
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hQ : p < Q := by
    simpa [Q] using mul_lt_mul_of_pos_left hq hp₀
  have hQ₀ : 0 < Q := hp₀.trans hQ
  have hqQ : q ≤ Q := by
    simpa [Q] using mul_le_mul_of_nonneg_right hp hq₀.le
  have hα : 0 ≤ α := sub_nonneg.mpr ((div_le_one hp₀).mpr hp)
  let r : ℝ := (α + 1 / Q)⁻¹
  have hr : 0 < r := inv_pos.mpr (add_pos_of_nonneg_of_pos hα (by positivity))
  have hrEq : 1 / r = α + 1 / Q := by simp [r]
  have hr₁ : 1 ≤ r := by
    have hh : α + 1 / Q ≤ 1 := by
      dsimp [α]
      linarith [one_div_le_one_div_of_le hp₀ hQ.le]
    dsimp [r]
    exact (one_le_inv₀ (by positivity)).2 hh
  have hri : 0 < 1 / r := by positivity
  have hri₁ : 1 / r ≤ 1 := (div_le_one hr).mpr hr₁
  let a := (p - 1) * r
  have ha₀ : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hp) hr.le
  have hgap : p - a = p * r / Q := by
    have he := hrEq
    dsimp [α] at he
    have ht : p * Q = (p * Q - Q + p) * r := by
      field_simp at he
      nlinarith
    dsimp [a]
    apply (eq_div_iff hQ₀.ne').2
    nlinarith
  have hgap₀ : 0 < p - a := by rw [hgap]; positivity
  have ha : a < p := sub_pos.mp hgap₀
  have hexp : 1 - a / p = r / Q := by
    calc
      1 - a / p = (p - a) / p := by field_simp
      _ = r / Q := by rw [hgap]; field_simp
  have hgapInv : 1 / (p - a) ≤ Q := by
    rw [div_le_iff₀ hgap₀, hgap]
    calc
      1 ≤ p * r := by simpa using mul_le_mul hp hr₁ zero_le_one hp₀.le
      _ = Q * (p * r / Q) := by field_simp
  let ν := μ.restrict Ω
  let K : E → E → ℝ≥0∞ := fun x y ↦ (ENNReal.ofReal ‖y - x‖) ^ (-(↑(dimension E - 1) : ℝ))
  have hk : Measurable (Function.uncurry K) := by dsimp [Function.uncurry, K]; fun_prop
  have hKsymm (x y : E) : K x y = K y x := by dsimp [K]; rw [norm_sub_rev]
  let L : ℝ := (S.toReal + 1) * Q
  let A := ENNReal.ofReal L * (μ Ω) ^ (r / Q)
  have hL₀ : 0 < L := by dsimp [L]; positivity
  have hrow (x : E) : (∫⁻ y, K x y ^ r ∂ν) ≤ A := by
    have he : (↑(dimension E - 1) : ℝ) = p - 1 := by
      dsimp [p]
      exact_mod_cast Nat.cast_sub hd
    have hpow (y : E) : K x y ^ r = (ENNReal.ofReal ‖y - x‖) ^ (-a) := by
      dsimp [K]
      rw [← ENNReal.rpow_mul, he, neg_mul]
    simp only [hpow]
    have hcoef : S / ENNReal.ofReal (p - a) + 1 ≤ ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_toReal hSTop, ← ENNReal.ofReal_div_of_pos hgap₀,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
      apply ENNReal.ofReal_le_ofReal
      unfold L
      have hh : S.toReal / (p - a) ≤ S.toReal * Q := by
        rw [div_eq_mul_one_div]
        gcongr
      nlinarith
    refine (kernel_bound μ ho.measurableSet hm₀ hmTop hd ha₀ ha x).trans ?_
    change (S / ENNReal.ofReal (p - a) + 1) * (μ Ω) ^ (1 - a / p) ≤ A
    rw [hexp]
    exact mul_le_mul_left hcoef _
  have hcol (y : E) : (∫⁻ x, K x y ^ r ∂ν) ≤ A := by
    simpa only [hKsymm _ y] using hrow y
  let F : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖fderiv ℝ u x‖
  let U : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |u x| * S
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have huCont : Continuous u := hu.continuous
  have huv : Continuous (fun x ↦ |u x| ^ q) :=
    huCont.abs.rpow_const (fun _ ↦ Or.inr hq₀.le)
  have hU : Measurable U := by dsimp [U]; fun_prop
  have hpoint (x : E) : U x ≤ ∫⁻ y, K x y * F y ∂ν := by
    rw [show (∫⁻ y, K x y * F y ∂ν) = ∫⁻ y, K x y * F y ∂μ by
      apply setLIntegral_eq_of_support_subset
      intro y hy
      by_contra h
      have hz : fderiv ℝ u y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hh ↦ h (hsu (tsupport_fderiv_subset ℝ hh)))
      apply hy
      simp only [F, hz, norm_zero, ENNReal.ofReal_zero, mul_zero]]
    exact representation μ hu hs.isCompact.isBounded x
  have hlarge := moment_bound ν hk hF hp hQ hr hrEq hrow hcol hpoint
  have hsmall := lower_moment ν hU hq₀ hqQ
  have hmq : 0 ≤ 1 / q - 1 / Q := sub_nonneg.mpr (one_div_le_one_div_of_le hq₀ hqQ)
  have hpInv : 0 ≤ 1 / p := by positivity
  have hA : A ^ (1 / r) = ENNReal.ofReal (L ^ (1 / r)) * (μ Ω) ^ (1 / Q) := by
    dsimp [A]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hri.le, ENNReal.ofReal_rpow_of_pos hL₀,
      ← ENNReal.rpow_mul]
    congr 2
    field_simp
  have hscaled :
      (∫⁻ x, U x ^ q ∂ν) ^ (1 / q) ≤
        ENNReal.ofReal (L ^ (1 / r)) * (μ Ω) ^ (1 / q) *
          (∫⁻ y, F y ^ p ∂ν) ^ (1 / p) := by
    refine hsmall.trans ?_
    rw [Measure.restrict_apply_univ]
    calc
      _ ≤ (A ^ (1 / r) * (∫⁻ y, F y ^ p ∂ν) ^ (1 / p)) *
          (μ Ω) ^ (1 / q - 1 / Q) := mul_le_mul_left hlarge _
      _ = _ := by
        rw [hA]
        have he : (μ Ω) ^ (1 / Q) * (μ Ω) ^ (1 / q - 1 / Q) = (μ Ω) ^ (1 / q) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hmq]
          congr 1
          ring
        rw [← he]
        ac_rfl
  have hUL : (∫⁻ x, U x ^ q ∂ν) ^ (1 / q) =
      S * (∫⁻ x, ENNReal.ofReal (|u x| ^ q) ∂ν) ^ (1 / q) := by
    have he (x : E) : U x ^ q = ENNReal.ofReal (|u x| ^ q) * S ^ q := by
      dsimp [U]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₀.le]
    simp only [he]
    rw [lintegral_mul_const _ huv.measurable.ennreal_ofReal,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
      ENNReal.rpow_rpow_inv hq₀.ne', mul_comm]
  have hiF : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ p) ν := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hc.norm.rpow_const (by intro x; exact Or.inr hp₀.le)
    · apply (hs.fderiv ℝ).comp_left (g := fun D ↦ ‖D‖ ^ p)
      simp [Real.zero_rpow hp₀.ne']
  have hFs : (∫⁻ x, F x ^ p ∂ν) =
      ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ p) ∂ν := by
    exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le
  have hfinite : ENNReal.ofReal (L ^ (1 / r)) * (μ Ω) ^ (1 / q) *
          (∫⁻ y, F y ^ p ∂ν) ^ (1 / p) ≠ ∞ := by
    rw [hFs]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hmTop))
      (ENNReal.rpow_ne_top_of_nonneg hpInv hiF.lintegral_lt_top.ne)
  have hreal := ENNReal.toReal_mono hfinite hscaled
  rw [hUL, hFs] at hreal
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hL₀.le _),
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) q) huv.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      fun x ↦ Real.rpow_nonneg (norm_nonneg (fderiv ℝ u x)) p) hiF.aestronglyMeasurable] at hreal
  have hL : L ^ (1 / r) ≤ (S.toReal + 1) * Real.exp 1 * p * q ^ α := by
    have hs' : (S.toReal + 1) ^ (1 / r) ≤ S.toReal + 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ S.toReal + 1) hri₁
    dsimp [L]
    rw [Real.mul_rpow (by positivity) hQ₀.le]
    calc
      _ ≤ (S.toReal + 1) * (Real.exp 1 * p * q ^ α) :=
        mul_le_mul hs' (by rw [hrEq]; exact growth hp hq Q α rfl rfl)
          (Real.rpow_nonneg hQ₀.le _) (by positivity)
      _ = _ := by ring
  change (∫ x, |u x| ^ q ∂ν) ^ (1 / q) ≤
    C * (μ Ω).toReal ^ (1 / q) * q ^ α *
      (∫ x, ‖fderiv ℝ u x‖ ^ p ∂ν) ^ (1 / p)
  apply (mul_le_mul_iff_right₀ hS).mp
  calc
    _ ≤ _ := hreal
    _ ≤ ((S.toReal + 1) * Real.exp 1 * p * q ^ α) * (μ Ω).toReal ^ (1 / q) *
        (∫ x, ‖fderiv ℝ u x‖ ^ p ∂ν) ^ (1 / p) := by
      gcongr
    _ = _ := by
      dsimp [C]
      field_simp

end SobolevMoment

theorem OMA.solution : type_of% @OMA.S_mo_303566.main := by
  intro N hN
  let E := EuclideanSpace ℝ (Fin N)
  have hd : Module.finrank ℝ E = N := by simp [E, finrank_euclideanSpace]
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by rwa [hd])
  obtain ⟨C, hC, h⟩ := SobolevMoment.estimate (volume : Measure E)
  refine ⟨C, hC, ?_⟩
  intro Ω ho hb q hq u hu hs hsu
  simpa only [SobolevMoment.dimension, hd] using h Ω ho hb q hq u (hu.of_le (by simp)) hs hsu
