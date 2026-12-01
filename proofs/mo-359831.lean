import OMAStatements.S_mo_359831
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology

namespace OMA.Mo359831

private theorem fourierBound (f : ℝ → ℂ) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_real_eq]
  simpa only [Circle.norm_smul] using
    (norm_integral_le_integral_norm (fun x : ℝ => Real.fourierChar (-(x * ξ)) • f x))

private theorem fourierContinuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private theorem supportedIntegrable {f : ℝ → ℂ} (hf : Continuous f)
    (hs : ∀ x, x ∉ Ioo (1 : ℝ) 2 → f x = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  refine (isCompact_Icc (a := (1 : ℝ)) (b := 2)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  intro x hx
  by_contra hn
  exact (Function.mem_support.mp hx) (hs x (fun h => hn (Ioo_subset_Icc_self h)))

private theorem inverseWeightIntegrable {s : ℝ} (hs : 1 / 2 < s) :
    IntegrableOn (fun ξ : ℝ => |ξ| ^ (-(2 * s))) (Icc (-(1 / 4) : ℝ) (1 / 4))ᶜ := by
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by
    simpa using (show (1 : ℝ) < 2 * s by linarith)
  have h := (integrable_one_add_norm (μ := (volume : Measure ℝ)) hdim).const_mul
    ((1 / 5 : ℝ) ^ (-(2 * s)))
  have hm : Measurable (fun ξ : ℝ => |ξ| ^ (-(2 * s))) := by
    simp only [Real.rpow_neg (abs_nonneg _)]
    apply Measurable.inv
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * s)).measurable.comp
      continuous_abs.measurable
  refine h.integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.compl :
    MeasurableSet (Icc (-(1 / 4) : ℝ) (1 / 4))ᶜ)] with ξ hξ
  have hξ' : 1 / 4 < |ξ| := by
    by_contra! hle
    exact hξ ⟨neg_le_of_abs_le hle, le_of_abs_le hle⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
    ← Real.mul_rpow (by norm_num : 0 ≤ (1 / 5 : ℝ)) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

private theorem cauchySchwarz {μ : Measure ℝ} {a b : ℝ → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha₀ : ∀ ξ, 0 ≤ a ξ) (hb₀ : ∀ ξ, 0 ≤ b ξ)
    (ha₂ : Integrable (fun ξ => a ξ ^ 2) μ) (hb₂ : Integrable (fun ξ => b ξ ^ 2) μ) :
    Integrable (fun ξ => a ξ * b ξ) μ ∧
      (∫ ξ, a ξ * b ξ ∂μ) ≤ Real.sqrt (∫ ξ, a ξ ^ 2 ∂μ) *
        Real.sqrt (∫ ξ, b ξ ^ 2 ∂μ) := by
  have haLp := (memLp_two_iff_integrable_sq ha).2 ha₂
  have hbLp := (memLp_two_iff_integrable_sq hb).2 hb₂
  refine ⟨memLp_one_iff_integrable.mp (hbLp.mul' haLp), ?_⟩
  have hh : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h₂ : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hh' := integral_mul_le_Lp_mul_Lq_of_nonneg hh (Filter.Eventually.of_forall ha₀)
    (Filter.Eventually.of_forall hb₀) (h₂.symm ▸ haLp) (h₂.symm ▸ hbLp)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hh'

private theorem supercritical (s : ℝ) (hs : 1 / 2 < s) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ℝ → ℂ), Continuous u → (∀ (x : ℝ), x ∉ Ioo (1 : ℝ) 2 → u x = 0) →
        Integrable (fun ξ : ℝ => |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) →
        ∀ x, ‖u x‖ ≤ C * Real.sqrt (∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := by
  let L : Set ℝ := Icc (-(1 / 4)) (1 / 4)
  have hL : MeasurableSet L := measurableSet_Icc
  let w (ξ : ℝ) := |ξ| ^ (-(2 * s))
  let K := Real.sqrt (∫ ξ in Lᶜ, w ξ)
  refine ⟨2 * (1 + K), by dsimp [K]; positivity, ?_⟩
  intro u hu hsupport henergy x
  have hu₁ := supportedIntegrable hu hsupport
  have hF := fourierContinuous hu₁
  let e (ξ : ℝ) := |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2
  have hw (ξ : ℝ) : 0 ≤ w ξ := Real.rpow_nonneg (abs_nonneg _) _
  have he (ξ : ℝ) : 0 ≤ e ξ := by dsimp [e]; positivity
  have hw₁ : IntegrableOn w Lᶜ := inverseWeightIntegrable hs
  have htail : IntegrableOn (fun ξ => ‖𝓕 u ξ‖) Lᶜ ∧
      (∫ ξ in Lᶜ, ‖𝓕 u ξ‖) ≤ K * Real.sqrt (∫ ξ, e ξ) := by
    have hsw : ∀ ξ, (Real.sqrt (w ξ)) ^ 2 = w ξ := fun ξ => Real.sq_sqrt (hw ξ)
    have hse : ∀ ξ, (Real.sqrt (e ξ)) ^ 2 = e ξ := fun ξ => Real.sq_sqrt (he ξ)
    have hw' : Integrable w (volume.restrict Lᶜ) := hw₁
    have he' : Integrable e (volume.restrict Lᶜ) := henergy.integrableOn
    obtain ⟨hab, hbound⟩ := cauchySchwarz
      hw'.aemeasurable.sqrt.aestronglyMeasurable he'.aemeasurable.sqrt.aestronglyMeasurable
      (fun ξ => Real.sqrt_nonneg (w ξ)) (fun ξ => Real.sqrt_nonneg (e ξ))
      (by simpa only [hsw] using hw') (by simpa only [hse] using he')
    have hprod : (fun ξ => Real.sqrt (w ξ) * Real.sqrt (e ξ)) =ᵐ[volume.restrict Lᶜ]
        fun ξ => ‖𝓕 u ξ‖ := by
      filter_upwards [ae_restrict_mem hL.compl] with ξ hξ
      have hξ₀ : 0 < |ξ| := by
        by_contra! hbad
        have hzero : ξ = 0 := abs_eq_zero.mp (le_antisymm hbad (abs_nonneg _))
        exact hξ (by rw [hzero]; change -(1 / 4 : ℝ) ≤ 0 ∧ 0 ≤ 1 / 4; norm_num)
      rw [← Real.sqrt_mul (hw ξ)]
      unfold w e
      rw [← mul_assoc, ← Real.rpow_add hξ₀, neg_add_cancel, Real.rpow_zero, one_mul,
        Real.sqrt_sq (norm_nonneg _)]
    refine ⟨hab.congr hprod, ?_⟩
    rw [integral_congr_ae hprod] at hbound
    simp only [hsw, hse] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (setIntegral_le_integral henergy (Filter.Eventually.of_forall he)))
      (Real.sqrt_nonneg _))
  have hlow : IntegrableOn (fun ξ => ‖𝓕 u ξ‖) L := hF.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hFuNorm : Integrable (fun ξ => ‖𝓕 u ξ‖) := by
    rw [← integrableOn_univ, ← union_compl_self L, integrableOn_union]
    exact ⟨hlow, htail.1⟩
  have hFu : Integrable (𝓕 u) := (integrable_norm_iff hF.aestronglyMeasurable).mp hFuNorm
  let I := ∫ ξ, ‖𝓕 u ξ‖
  let J := ∫ y, ‖u y‖
  have hinv (y : ℝ) : ‖u y‖ ≤ I := by
    rw [← hu₁.fourierInv_fourier_eq hFu (hu.continuousAt (x := y)),
      Real.fourierInv_eq_fourier_neg]
    exact fourierBound (𝓕 u) (-y)
  have hJI : J ≤ I := by
    have hzero : (Icc (1 : ℝ) 2).indicator (fun y => ‖u y‖) = fun y => ‖u y‖ := by
      funext y
      by_cases hy : y ∈ Icc (1 : ℝ) 2
      · exact indicator_of_mem hy _
      · rw [indicator_of_notMem hy, hsupport y (fun h => hy (Ioo_subset_Icc_self h)), norm_zero]
    calc
      J = ∫ y in Icc (1 : ℝ) 2, ‖u y‖ := by
        rw [← integral_indicator measurableSet_Icc, hzero]
      _ ≤ ∫ _ in Icc (1 : ℝ) 2, I :=
        setIntegral_mono_on hu₁.norm.integrableOn (integrableOn_const (by simp))
          measurableSet_Icc (fun y _ => hinv y)
      _ = I := by norm_num [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  have hlowBound : (∫ ξ in L, ‖𝓕 u ξ‖) ≤ (1 / 2 : ℝ) * J := by
    calc
      (∫ ξ in L, ‖𝓕 u ξ‖) ≤ ∫ _ in L, J :=
        setIntegral_mono_on hlow (integrableOn_const (by simp [L])) hL
          (fun ξ _ => fourierBound u ξ)
      _ = (1 / 2 : ℝ) * J := by
        norm_num [L, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  have hI : I ≤ 2 * (K * Real.sqrt (∫ ξ, e ξ)) := by
    have hsplit : (∫ ξ in L, ‖𝓕 u ξ‖) + (∫ ξ in Lᶜ, ‖𝓕 u ξ‖) = I :=
      integral_add_compl hL hFuNorm
    linarith [htail.2]
  change ‖u x‖ ≤ 2 * (1 + K) * Real.sqrt (∫ ξ, e ξ)
  exact (hinv x).trans (hI.trans (by nlinarith [Real.sqrt_nonneg (∫ ξ, e ξ)]))

private theorem fourierAdd {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  VectorFourier.fourierIntegral_add Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg

private theorem fourierDilation (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => f (a * x)) ξ = a⁻¹ • 𝓕 f (ξ / a) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  let g (y : ℝ) := Real.fourierChar (-(y * (ξ / a))) • f y
  calc
    (∫ x : ℝ, Real.fourierChar (-(x * ξ)) • f (a * x)) = ∫ x, g (a * x) := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [g]
      have h : x * ξ = (a * x) * (ξ / a) := by field_simp
      rw [← h]
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha)]

private theorem fourierTranslationNorm (f : ℝ → ℂ) (b ξ : ℝ) :
    ‖𝓕 (fun x => f (x + b)) ξ‖ = ‖𝓕 f ξ‖ := by
  have h (g : ℝ → ℂ) : 𝓕 g = Fourier.fourierIntegral Real.fourierChar volume g := by
    funext y
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  change ‖𝓕 (f ∘ fun x => x + b) ξ‖ = _
  rw [h, h, Fourier.fourierIntegral_comp_add_right, Circle.norm_smul]

private noncomputable def center : ℝ := 3 / 2

private noncomputable def centeredDilation (f : ℝ → ℂ) (a : ℝ) (x : ℝ) : ℂ :=
  f (a * (x - center))

private theorem normFourierCenteredDilation (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ‖𝓕 (centeredDilation f a) ξ‖ = ‖𝓕 f (ξ / a)‖ / a := by
  change ‖𝓕 (fun x => f (a * (x + -center))) ξ‖ = _
  rw [fourierTranslationNorm (fun x => f (a * x)), fourierDilation f ha, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  simp only [div_eq_mul_inv, mul_comm]

private noncomputable def weight (ξ : ℝ) : ℝ := 1 + |ξ|

private noncomputable def mass (f : ℝ → ℂ) (ξ : ℝ) : ℝ := weight ξ * ‖𝓕 f ξ‖

private noncomputable def energy (f : ℝ → ℂ) (ξ : ℝ) : ℝ := weight ξ * ‖𝓕 f ξ‖ ^ 2

private theorem weight_nonneg (ξ : ℝ) : 0 ≤ weight ξ := by
  unfold weight
  positivity

private theorem mass_nonneg (f : ℝ → ℂ) (ξ : ℝ) : 0 ≤ mass f ξ :=
  mul_nonneg (weight_nonneg ξ) (norm_nonneg _)

private theorem energy_nonneg (f : ℝ → ℂ) (ξ : ℝ) : 0 ≤ energy f ξ :=
  mul_nonneg (weight_nonneg ξ) (sq_nonneg _)

private theorem continuousMass {f : ℝ → ℂ} (h : Continuous (𝓕 f)) : Continuous (mass f) := by
  unfold mass weight
  fun_prop

private theorem continuousEnergy {f : ℝ → ℂ} (h : Continuous (𝓕 f)) :
    Continuous (energy f) := by
  unfold energy weight
  fun_prop

private theorem bump :
    ∃ f : 𝓢(ℝ, ℂ), f 0 = 1 ∧ ∀ x, x ∉ Ioo (- (1 / 2) : ℝ) (1 / 2) → f x = 0 := by
  have hmem : (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2) := by
    constructor <;> norm_num
  obtain ⟨f, hs, hc, hd, _, h₀⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds hmem)
  have hc' : HasCompactSupport (fun x => (f x : ℂ)) :=
    hc.comp_left Complex.ofReal_zero
  have hd' : ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hd
  refine ⟨hc'.toSchwartzMap hd', ?_, ?_⟩
  · change (f 0 : ℂ) = 1
    simp [h₀]
  · intro x hx
    change (f x : ℂ) = 0
    rw [Complex.ofReal_eq_zero]
    by_contra hn
    exact hx (hs (subset_tsupport _ hn))

private theorem dilationSupported {f : ℝ → ℂ}
    (hs : ∀ x, x ∉ Ioo (-(1 / 2) : ℝ) (1 / 2) → f x = 0) {a : ℝ} (ha : 1 ≤ a)
    (x : ℝ) (hx : x ∉ Ioo (1 : ℝ) 2) : centeredDilation f a x = 0 := by
  apply hs
  intro hax
  obtain ⟨hl, hr⟩ := hax
  change -(1 / 2) < a * (x - center) at hl
  change a * (x - center) < 1 / 2 at hr
  apply hx
  constructor
  · by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
      (show x - center ≤ 0 by unfold center; linarith)
    unfold center at hl hm
    linarith
  · by_contra! h
    have hm := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ x - center by unfold center; linarith)
    unfold center at hr hm
    linarith

private theorem dilationMass {f : ℝ → ℂ} (h : Integrable (mass f)) {a : ℝ} (ha : 1 ≤ a)
    (hF : Continuous (𝓕 (centeredDilation f a))) :
    Integrable (mass (centeredDilation f a)) ∧
      (∫ ξ, mass (centeredDilation f a) ξ) ≤ a * ∫ ξ, mass f ξ := by
  have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hdom (ξ : ℝ) : mass (centeredDilation f a) ξ ≤ mass f (ξ / a) := by
    unfold mass weight
    rw [normFourierCenteredDilation f ha₀, abs_div, abs_of_pos ha₀, ← mul_div_assoc,
      mul_comm (1 + |ξ|) _, mul_div_assoc, mul_comm ‖𝓕 f (ξ / a)‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [add_div]
    linarith [(div_le_one ha₀).2 ha]
  have hscale := (integrable_comp_div_iff (mass f) ha₀.ne').2 h
  have hm : Integrable (mass (centeredDilation f a)) :=
    hscale.mono' (continuousMass hF).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mass_nonneg _ _)]
        exact hdom ξ)
  refine ⟨hm, (integral_mono hm hscale hdom).trans_eq ?_⟩
  rw [Measure.integral_comp_div, abs_of_pos ha₀, smul_eq_mul]

private theorem endpoint (C : ℝ) :
    ∃ (u : ℝ → ℂ), Continuous u ∧ (∀ (x : ℝ), x ∉ Ioo (1 : ℝ) 2 → u x = 0) ∧
      Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) ∧
      ∃ (x : ℝ), C * Real.sqrt (∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) < ‖u x‖ := by
  obtain ⟨φ, hφ₀, hφs⟩ := bump
  let f : ℝ → ℂ := φ
  have hfMass : Integrable (mass f) := by
    have h := (𝓕 φ).integrable.norm.add ((𝓕 φ).integrable_pow_mul volume 1)
    change Integrable (fun ξ => (1 + |ξ|) * ‖𝓕 f ξ‖)
    simpa only [add_mul, one_mul, pow_one, Real.norm_eq_abs,
      f, SchwartzMap.fourier_coe, Pi.add_def] using h
  let B := ∫ x, ‖f x‖
  let J := ∫ ξ, mass f ξ
  let D := B * J + 2
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  have hJ : 0 ≤ J := integral_nonneg (mass_nonneg f)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  -- A sufficiently narrow bump adds one at the center and at most D to the energy.
  have construct (n : ℕ) : ∃ u : ℝ → ℂ, Continuous u ∧
      (∀ x, x ∉ Ioo (1 : ℝ) 2 → u x = 0) ∧ u center = (n : ℂ) ∧
      Integrable (mass u) ∧ Integrable (energy u) ∧ (∫ ξ, energy u ξ) ≤ (n : ℝ) * D := by
    induction n with
    | zero =>
      have hz : (𝓕 (0 : ℝ → ℂ)) = 0 := by ext ξ; simp [Real.fourier_real_eq]
      have hmz : mass (0 : ℝ → ℂ) = 0 := by ext ξ; simp [mass, hz]
      have hez : energy (0 : ℝ → ℂ) = 0 := by ext ξ; simp [energy, hz]
      refine ⟨0, continuous_const, fun _ _ => rfl, by simp, ?_, ?_, by simp [hez]⟩
      · rw [hmz]
        exact integrable_zero ℝ ℝ volume
      · rw [hez]
        exact integrable_zero ℝ ℝ volume
    | succ n ih =>
      obtain ⟨u, huc, hus, hu₀, huM, huE, huBound⟩ := ih
      let U := ∫ ξ, mass u ξ
      have hU : 0 ≤ U := integral_nonneg (mass_nonneg u)
      let a := 1 + B * U
      have ha : 1 ≤ a := le_add_of_nonneg_right (mul_nonneg hB hU)
      have ha₀ : 0 < a := lt_of_lt_of_le zero_lt_one ha
      let v := centeredDilation f a
      have hvc : Continuous v := φ.continuous.comp (by unfold center; fun_prop)
      have hvs : ∀ x, x ∉ Ioo (1 : ℝ) 2 → v x = 0 := dilationSupported hφs ha
      have hv₀ : v center = 1 := by simp [v, centeredDilation, f, hφ₀]
      have hui₁ := supportedIntegrable huc hus
      have hvi₁ := supportedIntegrable hvc hvs
      have hFv := fourierContinuous hvi₁
      have hFuv := fourierContinuous (hui₁.add hvi₁)
      obtain ⟨hvM, hvMassBound⟩ := dilationMass hfMass ha hFv
      have hvSup (ξ : ℝ) : ‖𝓕 v ξ‖ ≤ B / a := by
        rw [normFourierCenteredDilation f ha₀]
        exact div_le_div_of_nonneg_right (fourierBound f _) ha₀.le
      have hvPt (ξ : ℝ) : energy v ξ ≤ (B / a) * mass v ξ := by
        unfold energy mass
        rw [pow_two, ← mul_assoc, mul_comm (B / a)]
        exact mul_le_mul_of_nonneg_left (hvSup ξ) (mass_nonneg v ξ)
      have hvDom := hvM.const_mul (B / a)
      have hvE : Integrable (energy v) := hvDom.mono' (continuousEnergy hFv).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (energy_nonneg _ _)]
          exact hvPt ξ)
      have hvBound : (∫ ξ, energy v ξ) ≤ B * J := by
        calc
          (∫ ξ, energy v ξ) ≤ ∫ ξ, (B / a) * mass v ξ := integral_mono hvE hvDom hvPt
          _ = (B / a) * ∫ ξ, mass v ξ := integral_const_mul _ _
          _ ≤ (B / a) * (a * J) :=
            mul_le_mul_of_nonneg_left hvMassBound (div_nonneg hB ha₀.le)
          _ = B * J := by rw [← mul_assoc, div_mul_cancel₀ _ ha₀.ne']
      have hFadd := fourierAdd hui₁ hvi₁
      have hmassPt (ξ : ℝ) : mass (u + v) ξ ≤ mass u ξ + mass v ξ := by
        unfold mass
        rw [hFadd, Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_nonneg ξ)
      have hmassUV : Integrable (mass (u + v)) :=
        (huM.add hvM).mono' (continuousMass hFuv).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_of_nonneg (mass_nonneg _ _)]
            exact hmassPt ξ)
      let cross (ξ : ℝ) := (2 * (B / a)) * mass u ξ
      have hcross : Integrable cross := huM.const_mul _
      have henergyPt (ξ : ℝ) : energy (u + v) ξ ≤ energy u ξ + energy v ξ + cross ξ := by
        calc
          energy (u + v) ξ ≤ weight ξ * (‖𝓕 u ξ‖ + ‖𝓕 v ξ‖) ^ 2 := by
            unfold energy
            rw [hFadd, Pi.add_apply]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (weight_nonneg ξ)
          _ = energy u ξ + energy v ξ + (2 * ‖𝓕 v ξ‖) * mass u ξ := by
            unfold energy mass
            ring
          _ ≤ energy u ξ + energy v ξ + cross ξ := by
            dsimp [cross]
            gcongr
            · exact mass_nonneg _ _
            · exact hvSup ξ
      have hdom := (huE.add hvE).add hcross
      have henergyUV : Integrable (energy (u + v)) :=
        hdom.mono' (continuousEnergy hFuv).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_of_nonneg (energy_nonneg _ _)]
            exact henergyPt ξ)
      have hcrossBound : (∫ ξ, cross ξ) ≤ 2 := by
        have hratio : B / a * U ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one ha₀]
          dsimp [a]
          linarith
        unfold cross
        rw [integral_const_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)
      refine ⟨u + v, huc.add hvc, fun x hx => by simp [hus x hx, hvs x hx],
        by simp [hu₀, hv₀, Nat.cast_succ], hmassUV, henergyUV, ?_⟩
      calc
        (∫ ξ, energy (u + v) ξ) ≤ ∫ ξ, energy u ξ + energy v ξ + cross ξ :=
          integral_mono henergyUV hdom henergyPt
        _ = (∫ ξ, energy u ξ) + (∫ ξ, energy v ξ) + ∫ ξ, cross ξ := by
          have hadd : Integrable (fun ξ => energy u ξ + energy v ξ) := huE.add hvE
          rw [integral_add hadd hcross, integral_add huE hvE]
        _ ≤ ((n + 1 : ℕ) : ℝ) * D := by push_cast; dsimp [D]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 * D)
  obtain ⟨u, huc, hus, hu₀, _, huE, huBound⟩ := construct n
  let E := ∫ ξ, energy u ξ
  have hE : 0 ≤ E := integral_nonneg (energy_nonneg u)
  have hn₀ : 0 < (n : ℝ) := (mul_nonneg (sq_nonneg C) hD).trans_lt hn
  refine ⟨u, huc, hus, huE, center, ?_⟩
  change C * Real.sqrt E < ‖u center‖
  rw [hu₀, Complex.norm_natCast]
  have hsquare : (C * Real.sqrt E) ^ 2 < (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hE]
    calc
      C ^ 2 * E ≤ C ^ 2 * ((n : ℝ) * D) := mul_le_mul_of_nonneg_left huBound (sq_nonneg C)
      _ = (n : ℝ) * (C ^ 2 * D) := by ring
      _ < (n : ℝ) ^ 2 := by simpa only [pow_two] using mul_lt_mul_of_pos_left hn hn₀
  exact (le_abs_self _).trans_lt (by simpa only [abs_of_pos hn₀] using sq_lt_sq.mp hsquare)

end OMA.Mo359831

theorem OMA.solution : type_of% @OMA.S_mo_359831.main := by
  constructor
  · exact OMA.Mo359831.supercritical
  · exact OMA.Mo359831.endpoint
