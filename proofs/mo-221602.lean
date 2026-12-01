import OMAStatements.S_mo_221602

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.S_mo_221602

private lemma fourier_band (T : ℝ) (hT : 0 ≤ T) {x : ℝ} (hx : x ≠ 0) :
    𝓕 ((band T).indicator (fun _ : ℝ ↦ (1 : ℂ))) x =
      (1 / (Real.pi : ℂ)) * ((Real.sin (T * x) / x : ℝ) : ℂ) := by
  let a := T / (2 * Real.pi)
  let c := -(2 * Real.pi * x)
  let phase : ℝ → ℂ := fun w ↦ Complex.exp ((w : ℂ) * Complex.I)
  have ha : -a ≤ a := by dsimp [a]; linarith [div_nonneg hT (by positivity : 0 ≤ 2 * Real.pi)]
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by positivity) hx)
  have hend : c * a = -(T * x) := by
    dsimp [c, a]
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hstart : c * (-a) = -(-(T * x)) := by rw [mul_neg, hend]
  have hphase (w : ℝ) : -2 * Real.pi * (w * x) = c * w := by dsimp [c]; ring
  have hintegrand (w : ℝ) :
      phase (c * w) * ((band T).indicator (fun _ : ℝ ↦ (1 : ℂ))) w =
        (band T).indicator (fun v ↦ phase (c * v)) w := by
    by_cases hw : w ∈ band T <;> simp [hw]
  rw [Real.fourier_eq']
  simp only [Real.inner_apply, hphase, smul_eq_mul]
  -- The exponential integral is a sine after rescaling the frequency.
  simp_rw [show ∀ w : ℝ, Complex.exp (↑(c * w) * Complex.I) = phase (c * w) from fun _ ↦ rfl,
    hintegrand]
  have hs : MeasurableSet (band T) := measurableSet_Ioc
  rw [integral_indicator hs]
  change (∫ w in Ioc (-a) a, phase (c * w)) = _
  rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_comp_mul_left phase hc,
    hstart, hend]
  unfold phase
  rw [integral_exp_mul_I_eq_sin, Real.sin_neg, Complex.real_smul]
  push_cast
  dsimp [c]
  push_cast
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

-- adapted from `integral_schwartz_mul_gaussian` in proofs/erdos-1150.lean
private lemma integral_fourier_band {f : ℝ → ℂ} (hf : Integrable f) (T : ℝ) :
    (∫ w in band T, 𝓕 f w) =
      ∫ x, f x * 𝓕 ((band T).indicator (fun _ : ℝ ↦ (1 : ℂ))) x := by
  let g := (band T).indicator (fun _ : ℝ ↦ (1 : ℂ))
  have hs : MeasurableSet (band T) := measurableSet_Ioc
  have hg : Integrable g :=
    (integrable_indicator_iff hs).2 (integrableOn_const (by
      rw [band, Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top))
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner hf hg
  have hpair : (∫ w, (𝓕 f) w * g w) = ∫ x, f x * (𝓕 g) x := by
    simpa only [flip_innerₗ, smul_eq_mul] using! h
  have hband : (fun w ↦ (𝓕 f) w * g w) = (band T).indicator (𝓕 f) := by
    funext w
    by_cases hw : w ∈ band T <;> simp [g, hw]
  rw [hband, integral_indicator hs] at hpair
  exact hpair

end OMA.S_mo_221602

open OMA.S_mo_221602

theorem OMA.solution : type_of% @OMA.S_mo_221602.main := by
  intro f hcontinuous hf hfourier T hT
  have hf0 : f 0 = ∫ w, 𝓕 f w := by
    simpa [Real.fourierInv_eq'] using
      (hf.fourierInv_fourier_eq hfourier (hcontinuous.continuousAt (x := 0))).symm
  have htruncated : (∫ w in band T, 𝓕 f w) =
      (1 / (Real.pi : ℂ)) *
        (∫ x : ℝ, f x * ((Real.sin (T * x) / x : ℝ) : ℂ)) := by
    rw [integral_fourier_band hf, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    rw [fourier_band T hT hx]
    ring
  have hs : MeasurableSet (band T) := measurableSet_Ioc
  rw [← htruncated, hf0, ← setIntegral_compl hs hfourier]
  exact norm_integral_le_integral_norm _
