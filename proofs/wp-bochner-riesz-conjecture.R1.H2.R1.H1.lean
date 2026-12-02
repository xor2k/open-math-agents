import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1
import Mathlib

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

/-- A Bochner–Riesz bound on the Schwartz `L^p` unit sphere extends by homogeneity. -/
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro unitBound n hn p δ hp hδ hcritical
  obtain ⟨C, hC⟩ := unitBound n hn p δ hp hδ ((le_max_left _ _).trans_lt hcritical)
  refine ⟨(C : ℝ≥0), ?_⟩
  intro f
  let E := EuclideanSpace ℝ (Fin n)
  let q := ENNReal.ofReal p
  let T (g : E → ℂ) : E → ℂ :=
    𝓕⁻ (fun ξ : E => ((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) * 𝓕 g ξ)
  have fourier_smul (c : ℂ) (g : E → ℂ) : 𝓕 (c • g) = c • 𝓕 g :=
    VectorFourier.fourierIntegral_const_smul _ _ _ g c
  have fourierInv_smul (c : ℂ) (g : E → ℂ) : 𝓕⁻ (c • g) = c • 𝓕⁻ g :=
    VectorFourier.fourierIntegral_const_smul _ _ _ g c
  have hT_smul (c : ℂ) (g : E → ℂ) : T (c • g) = c • T g := by
    unfold T
    rw [fourier_smul, ← fourierInv_smul]
    congr 1
    funext ξ
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  let N := eLpNorm (f : E → ℂ) q volume
  change eLpNorm (T f) q volume ≤ ((C : ℝ≥0) : ℝ≥0∞) * N
  simp only [ENNReal.coe_natCast]
  by_cases hN : N = 0
  · have hq : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hp)
    have hf_ae : (f : E → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hq).mp hN
    have hf_zero : (f : E → ℂ) = 0 := Measure.eq_of_ae_eq hf_ae f.continuous continuous_zero
    have hT_zero : T 0 = 0 := by simpa using hT_smul (0 : ℂ) (f : E → ℂ)
    rw [hf_zero, hT_zero, eLpNorm_zero, hN, mul_zero]
  · have hN_top : N ≠ ⊤ := (f.eLpNorm_lt_top q volume).ne
    let c : ℂ := ((N⁻¹).toReal : ℝ)
    have hc : ‖c‖ₑ = N⁻¹ := calc
      ‖c‖ₑ = ‖(N⁻¹).toReal‖ₑ := by simp only [c, enorm_eq_nnnorm, Complex.nnnorm_real]
      _ = N⁻¹ := by rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hN)]
    have hunit : eLpNorm (⇑(c • f)) q volume = 1 := by
      change eLpNorm (c • (f : E → ℂ)) q volume = 1
      rw [eLpNorm_const_smul, hc]
      exact ENNReal.inv_mul_cancel hN hN_top
    have hbound := hC (c • f) hunit
    change eLpNorm (T (c • (f : E → ℂ))) q volume ≤ (C : ℝ≥0∞) at hbound
    rw [hT_smul, eLpNorm_const_smul, hc] at hbound
    exact (ENNReal.mul_inv_le_iff hN hN_top).mp (by rwa [mul_comm])
