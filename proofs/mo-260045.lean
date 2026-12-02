import OMAStatements.S_mo_260045

open MeasureTheory Metric Set Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap ComplexConjugate

namespace OMA.P_mo_260045

open OMA.S_mo_260045

private noncomputable abbrev volC : Measure ℂ := volume
private abbrev L2C : Type := Lp ℂ 2 volC

/-- The integral Fourier transform agrees almost everywhere with the Plancherel transform
on functions in both $L^1$ and $L^2$. -/
private lemma fourier_ae {f : ℂ → ℂ} (h₁ : Integrable f volC) (h₂ : MemLp f 2 volC) :
    ((𝓕 (h₂.toLp f) : L2C) : ℂ → ℂ) =ᵐ[volC] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h₂.toLp f))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  let φ : SchwartzMap ℂ ℂ := hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hφ (x : ℂ) : φ x = (g x : ℂ) := rfl
  calc
    (∫ x, g x • (𝓕 (h₂.toLp f) : L2C) x) =
        (Lp.toTemperedDistribution (𝓕 (h₂.toLp f))) φ := by
      simp only [Lp.toTemperedDistribution_apply, hφ, Complex.real_smul, smul_eq_mul]
    _ = (𝓕 (Lp.toTemperedDistribution (h₂.toLp f))) φ := by
      rw [Lp.fourier_toTemperedDistribution_eq]
    _ = ∫ x, (𝓕 φ) x • f x := by
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, g x • 𝓕 f x := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℂ) Real.continuous_fourierChar (innerSL ℝ).continuous₂
        (φ.integrable (μ := volC)) h₁
      have hflip : (innerₗ ℂ).flip = innerₗ ℂ :=
        LinearMap.ext₂ fun x y => real_inner_comm x y
      rw [hflip] at h
      rw [SchwartzMap.fourier_coe]
      change (∫ x, 𝓕 (φ : ℂ → ℂ) x • f x) = _
      rw [show (∫ x, 𝓕 (φ : ℂ → ℂ) x • f x) = ∫ x, φ x • 𝓕 f x from h]
      simp only [hφ, Complex.real_smul, smul_eq_mul]

private lemma fourier_memLp {f : ℂ → ℂ} (h₁ : Integrable f volC) (h₂ : MemLp f 2 volC) :
    MemLp (𝓕 f) 2 volC :=
  (memLp_congr_ae (fourier_ae h₁ h₂)).mp (Lp.memLp _)

private lemma integral_sq_eq {f : ℂ → ℂ} (hf : MemLp f 2 volC) :
    (∫ x, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  let F : L2C := hf.toLp f
  calc
    (∫ x, ‖f x‖ ^ 2) = ∫ x, ‖F x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      change F x = f x at hx
      rw [hx]
    _ = ‖F‖ ^ 2 := by
      apply Complex.ofReal_injective
      calc
        ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) = ∫ x, inner ℂ (F x) (F x) := by
          rw [← integral_complex_ofReal]
          simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
          rfl
        _ = inner ℂ F F := (L2.inner_def F F).symm
        _ = ((‖F‖ ^ 2 : ℝ) : ℂ) := by
          simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
          rfl

private lemma plancherel_integral {f : ℂ → ℂ} (h₁ : Integrable f volC) (h₂ : MemLp f 2 volC) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  calc
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖(𝓕 (h₂.toLp f) : L2C) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [fourier_ae h₁ h₂] with x hx
      rw [hx]
    _ = ‖𝓕 (h₂.toLp f)‖ ^ 2 := by
      rw [integral_sq_eq (Lp.memLp _), Lp.toLp_coeFn]
    _ = ∫ x, ‖f x‖ ^ 2 := by
      rw [Lp.norm_fourier_eq, integral_sq_eq h₂]

private noncomputable def band (r : ℝ) (x : ℂ) : ℂ :=
  r⁻¹ • disk r x

private lemma band_eq_indicator (r : ℝ) :
    band r = (ball (0 : ℂ) r).indicator (fun _ => (↑(r⁻¹) : ℂ)) := by
  funext x
  by_cases hx : x ∈ ball (0 : ℂ) r <;> simp [band, disk, hx, Complex.real_smul]

private lemma band_memLp (r : ℝ) (p : ℝ≥0∞) : MemLp (band r) p volC := by
  rw [band_eq_indicator]
  exact memLp_indicator_const p measurableSet_ball _ (Or.inr measure_ball_lt_top.ne)

private lemma band_integrable (r : ℝ) : Integrable (band r) volC :=
  memLp_one_iff_integrable.mp (band_memLp r 1)

private lemma disk_radial_fourier (a : ℂ) :
    𝓕 (disk 1) a = 𝓕 (disk 1) (↑‖a‖ : ℂ) := by
  by_cases ha : a = 0
  · simp [ha]
  let u := a / (↑‖a‖ : ℂ)
  have han : (↑‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  have hu : ‖u‖ = 1 := by
    simp [u, norm_ne_zero_iff.mpr ha]
  let U := Units.mk0 u (div_ne_zero ha han)
  let A : ℂ ≃ₗᵢ[ℝ] ℂ :=
    ⟨U.mulLeftLinearEquiv ℝ ℂ, fun x => by
      change ‖u * x‖ = ‖x‖
      rw [norm_mul, hu, one_mul]⟩
  have hd : disk 1 ∘ A = disk 1 := by
    funext x
    have hm : A x ∈ ball (0 : ℂ) 1 ↔ x ∈ ball (0 : ℂ) 1 := by
      simp [mem_ball, dist_zero_right]
    by_cases hx : x ∈ ball (0 : ℂ) 1 <;> simp [disk, hx, hm]
  have hA : A (↑‖a‖ : ℂ) = a := by
    change (a / (↑‖a‖ : ℂ)) * (↑‖a‖ : ℂ) = a
    exact div_mul_cancel₀ _ han
  simpa only [hd, hA] using (Real.fourier_comp_linearIsometry A (disk 1) (↑‖a‖ : ℂ)).symm

private lemma disk_rescale {r : ℝ} (hr : 0 < r) (x : ℂ) :
    disk 1 (r⁻¹ • x) = disk r x := by
  have h : r⁻¹ • x ∈ ball (0 : ℂ) 1 ↔ x ∈ ball (0 : ℂ) r := by
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [← div_eq_inv_mul, div_lt_iff₀ hr, one_mul]
  by_cases hx : x ∈ ball (0 : ℂ) r <;>
    simp only [disk, h, hx, indicator_of_mem, indicator_of_notMem, not_false_eq_true]

private lemma fourier_band {r : ℝ} (hr : 0 < r) (a : ℂ) :
    𝓕 (band r) a = r • 𝓕 (disk 1) (r • a) := by
  have hphase (x : ℂ) : inner ℝ (r⁻¹ • x) (r • a) = inner ℝ x a := by
    rw [inner_smul_left, inner_smul_right]
    change r⁻¹ * (r * inner ℝ x a) = inner ℝ x a
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have h : 𝓕 (disk r) a = r ^ 2 • 𝓕 (disk 1) (r • a) := by
    simpa only [Complex.finrank_real_complex, disk_rescale hr, hphase, ← Real.fourier_eq]
      using Measure.integral_comp_inv_smul_of_nonneg volC
        (fun x : ℂ => Real.fourierChar (-inner ℝ x (r • a)) • disk 1 x) (R := r) hr.le
  calc
    𝓕 (band r) a = r⁻¹ • 𝓕 (disk r) a := by
      simp only [Real.fourier_eq, band, ← integral_smul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => smul_comm _ _ _
    _ = r • 𝓕 (disk 1) (r • a) := by
      rw [h, smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private lemma kernel_ae_fourier {ρ : ℝ} (hρ : 0 < ρ) :
    kernel ρ =ᵐ[volC] 𝓕 (band (ρ / (2 * Real.pi))) := by
  let r := ρ / (2 * Real.pi)
  have hr : 0 < r := div_pos hρ (by positivity)
  filter_upwards [Measure.ae_ne volC (0 : ℂ)] with a ha
  have hn : (↑‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  have harg : ρ * ‖a‖ / (2 * Real.pi) = r * ‖a‖ := by unfold r; ring
  change kernel ρ a = 𝓕 (band r) a
  rw [fourier_band hr, disk_radial_fourier, norm_smul, Real.norm_of_nonneg hr.le,
    kernel, besselOne, harg, Complex.real_smul, Complex.ofReal_mul]
  field_simp [hn]

private lemma band_norm_le {r : ℝ} (hr : 0 < r) (x : ℂ) : ‖band r x‖ ≤ r⁻¹ := by
  rw [band_eq_indicator]
  by_cases hx : x ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  · rw [indicator_of_notMem hx, norm_zero]
    exact inv_nonneg.mpr hr.le

private lemma band_energy {r : ℝ} (hr : 0 < r) : (∫ x, ‖band r x‖ ^ 2) = Real.pi := by
  have heq : (fun x => ‖band r x‖ ^ 2) =
      (ball (0 : ℂ) r).indicator (fun _ => (r⁻¹) ^ 2) := by
    rw [band_eq_indicator]
    funext x
    by_cases hx : x ∈ ball (0 : ℂ) r <;> simp [hx]
  rw [heq, integral_indicator measurableSet_ball, setIntegral_const, measureReal_def,
    Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul]
  field_simp

private lemma conj_band (r : ℝ) (x : ℂ) : conj (band r x) = band r x := by
  rw [band_eq_indicator]
  by_cases hx : x ∈ ball (0 : ℂ) r <;> simp [hx]

private noncomputable def modulated (r : ℝ) (k : ℂ) : ℂ → ℂ :=
  (fun x => (Real.fourierChar (inner ℝ x k) : ℂ)) * band r

private lemma modulated_memLp (r : ℝ) (k : ℂ) (p : ℝ≥0∞) :
    MemLp (modulated r k) p volC := by
  have hc : Continuous (fun x : ℂ => (Real.fourierChar (inner ℝ x k) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  apply (band_memLp r p).mono
  · exact hc.aestronglyMeasurable.mul (band_memLp r p).aestronglyMeasurable
  · exact Eventually.of_forall fun x => (Circle.norm_smul _ (band r x)).le

private lemma conj_fourier_modulated (r : ℝ) (k a : ℂ) :
    conj (𝓕 (modulated r k) a) = 𝓕 (band r) (k - a) := by
  simp only [Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have harg : -inner ℝ x (k - a) = inner ℝ x a + -inner ℝ x k := by
    rw [inner_sub_right]
    ring
  simp only [modulated, Pi.mul_apply, Circle.smul_def, smul_eq_mul, map_mul, Circle.starRingEnd_addChar, conj_band,
    neg_neg, harg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

/-- Pairing with the translated Fourier transform of the disk multiplier is equivalent
to multiplying by the disk multiplier on the Fourier side. -/
private lemma convolution_band {r : ℝ} {g : ℂ → ℂ} (hg : MemLp g 2 volC) (k : ℂ) :
    (∫ a, g a * 𝓕 (band r) (k - a)) =
      𝓕 (fun x => band r x * (𝓕⁻ (hg.toLp g) : L2C) x) k := by
  let h := modulated r k
  have h₂ : MemLp h 2 volC := modulated_memLp r k 2
  have h₁ : Integrable h volC := memLp_one_iff_integrable.mp (modulated_memLp r k 1)
  let G : L2C := hg.toLp g
  let H : L2C := h₂.toLp h
  calc
    (∫ a, g a * 𝓕 (band r) (k - a)) = inner ℂ (𝓕 H) G := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp, fourier_ae h₁ h₂] with x hxg hxh
      change G x = g x at hxg
      change (𝓕 H : L2C) x = 𝓕 h x at hxh
      rw [RCLike.inner_apply, hxg, hxh, conj_fourier_modulated]
    _ = inner ℂ H (𝓕⁻ G) := by
      rw [← Lp.inner_fourier_eq H (𝓕⁻ G), fourier_fourierInv_eq]
    _ = 𝓕 (fun x => band r x * (𝓕⁻ G : L2C) x) k := by
      rw [L2.inner_def, Real.fourier_eq]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      change H x = modulated r k x at hx
      simp only [RCLike.inner_apply, hx, modulated, Pi.mul_apply, Circle.smul_def, smul_eq_mul, map_mul,
        Circle.starRingEnd_addChar, conj_band]
      ring

private lemma estimate {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ k : ℂ, IntegrableOn (fun a => kernel ρ a * kernel ρ (k - a)) exterior) ∧
    IntegrableOn (fun k => ‖conv ρ k‖ ^ 2) exterior ∧
    (∫ k in exterior, ‖conv ρ k‖ ^ 2) ≤ (2 * Real.pi) ^ 2 * Real.pi / ρ ^ 2 := by
  let r := ρ / (2 * Real.pi)
  have hr : 0 < r := div_pos hρ (by positivity)
  have hker : kernel ρ =ᵐ[volC] 𝓕 (band r) := kernel_ae_fourier hρ
  have hk : MemLp (kernel ρ) 2 volC :=
    (memLp_congr_ae hker).mpr (fourier_memLp (band_integrable r) (band_memLp r 2))
  have hs : MeasurableSet exterior :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  let g := exterior.indicator (kernel ρ)
  have hg : MemLp g 2 volC := hk.indicator hs
  let v : L2C := 𝓕⁻ (hg.toLp g)
  let m : ℂ → ℂ := fun x => band r x * v x
  have hv : MemLp (v : ℂ → ℂ) 2 volC := Lp.memLp v
  have hm₁ : Integrable m volC := (band_memLp r 2).integrable_mul hv
  have hbound (x : ℂ) : ‖m x‖ ≤ r⁻¹ * ‖v x‖ := by
    rw [show ‖m x‖ = ‖band r x‖ * ‖v x‖ from norm_mul _ _]
    exact mul_le_mul_of_nonneg_right (band_norm_le hr x) (norm_nonneg _)
  have hm₂ : MemLp m 2 volC := by
    refine (hv.const_mul (↑(r⁻¹) : ℂ)).mono
      ((band_memLp r 2).aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro x
    calc
      ‖m x‖ ≤ r⁻¹ * ‖v x‖ := hbound x
      _ = ‖(↑(r⁻¹) : ℂ) * v x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hconv (k : ℂ) : conv ρ k = 𝓕 m k := by
    have hshift := hker.comp_tendsto
      (Measure.measurePreserving_sub_left volC k).quasiMeasurePreserving.tendsto_ae
    unfold conv
    rw [← integral_indicator hs, ← convolution_band hg k (r := r)]
    apply integral_congr_ae
    filter_upwards [hshift] with a ha
    change kernel ρ (k - a) = 𝓕 (band r) (k - a) at ha
    by_cases has : a ∈ exterior <;> simp [g, has, ha]
  have hconvInt : Integrable (fun k => ‖conv ρ k‖ ^ 2) volC := by
    simp_rw [hconv]
    exact (fourier_memLp hm₁ hm₂).integrable_norm_pow (p := 2) (by decide)
  refine ⟨?_, hconvInt.integrableOn, ?_⟩
  · intro k
    exact (hk.integrable_mul (hk.comp_measurePreserving
      (Measure.measurePreserving_sub_left volC k))).integrableOn
  have hkEnergy : (∫ x, ‖kernel ρ x‖ ^ 2) = Real.pi := calc
    (∫ x, ‖kernel ρ x‖ ^ 2) = ∫ x, ‖𝓕 (band r) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hker] with x hx
      rw [hx]
    _ = ∫ x, ‖band r x‖ ^ 2 := plancherel_integral (band_integrable r) (band_memLp r 2)
    _ = Real.pi := band_energy hr
  have hgEnergy : (∫ x, ‖g x‖ ^ 2) ≤ Real.pi := by
    rw [← hkEnergy]
    refine integral_mono_ae (hg.integrable_norm_pow (p := 2) (by decide))
      (hk.integrable_norm_pow (p := 2) (by decide)) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ exterior <;> simp [g, hx]
  have hvEnergy : (∫ x, ‖v x‖ ^ 2) ≤ Real.pi := by
    rw [integral_sq_eq hv, Lp.toLp_coeFn, ← Lp.norm_fourier_eq v]
    change ‖𝓕 (𝓕⁻ (hg.toLp g))‖ ^ 2 ≤ Real.pi
    rw [fourier_fourierInv_eq, ← integral_sq_eq hg]
    exact hgEnergy
  calc
    (∫ k in exterior, ‖conv ρ k‖ ^ 2) ≤ ∫ k, ‖conv ρ k‖ ^ 2 :=
      setIntegral_le_integral hconvInt (Eventually.of_forall fun _ => sq_nonneg _)
    _ = ∫ k, ‖𝓕 m k‖ ^ 2 := by simp_rw [hconv]
    _ = ∫ x, ‖m x‖ ^ 2 := plancherel_integral hm₁ hm₂
    _ ≤ ∫ x, (r⁻¹) ^ 2 * ‖v x‖ ^ 2 := by
      refine integral_mono_ae (hm₂.integrable_norm_pow (p := 2) (by decide))
        ((hv.integrable_norm_pow (p := 2) (by decide)).const_mul _) (Eventually.of_forall fun x => ?_)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2).trans_eq (mul_pow _ _ _)
    _ = (r⁻¹) ^ 2 * (∫ x, ‖v x‖ ^ 2) := integral_const_mul _ _
    _ ≤ (r⁻¹) ^ 2 * Real.pi := mul_le_mul_of_nonneg_left hvEnergy (sq_nonneg _)
    _ = (2 * Real.pi) ^ 2 * Real.pi / ρ ^ 2 := by
      dsimp [r]
      rw [inv_div, div_pow]
      ring

end OMA.P_mo_260045

theorem OMA.solution : type_of% @OMA.S_mo_260045.main := by
  refine ⟨(2 * Real.pi) ^ 2 * Real.pi, by positivity, fun ρ hρ => ?_⟩
  exact OMA.P_mo_260045.estimate (lt_of_lt_of_le zero_lt_one hρ)
