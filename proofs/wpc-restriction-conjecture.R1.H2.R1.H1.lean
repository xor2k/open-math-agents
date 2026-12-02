import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC, hbound⟩ := h n hn p hp
  refine ⟨(C : ℝ), Nat.cast_pos.mpr hC, ?_⟩
  intro g hg
  let σ : Measure (EuclideanSpace ℝ (Fin n)) := volume.toSphere.map Subtype.val
  let E (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
    ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * f w ∂σ
  change ∀ f, AEStronglyMeasurable f σ → (∀ᵐ w ∂σ, ‖f w‖ ≤ 1) →
    eLpNorm (E f) (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) at hbound
  change eLpNorm (E g) (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C * eLpNorm g ⊤ σ
  change MemLp g ⊤ σ at hg
  by_cases hzero : eLpNorm g ⊤ σ = 0
  · have hgzero : g =ᵐ[σ] 0 :=
      (eLpNorm_eq_zero_iff hg.aestronglyMeasurable ENNReal.top_ne_zero).mp hzero
    have hEzero : E g = 0 := by
      funext x
      calc
        E g x = ∫ w, (0 : ℂ) ∂σ := by
          apply integral_congr_ae
          filter_upwards [hgzero] with w hw
          simp [show g w = 0 from hw]
        _ = 0 := integral_zero _ _
    simp [hEzero]
  let r := (eLpNorm g ⊤ σ).toReal
  have hr : 0 < r := ENNReal.toReal_pos hzero hg.eLpNorm_ne_top
  let u : EuclideanSpace ℝ (Fin n) → ℂ := r⁻¹ • g
  have hu : ∀ᵐ w ∂σ, ‖u w‖ ≤ 1 := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := σ)] with w hw
    rw [← eLpNorm_exponent_top] at hw
    have hw' : ‖g w‖ ≤ r := by
      simpa only [r, toReal_enorm] using
        (ENNReal.toReal_le_toReal (by simp) hg.eLpNorm_ne_top).2 hw
    have hinv := inv_nonneg.mpr hr.le
    simpa only [u, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hinv,
      inv_mul_cancel₀ hr.ne'] using
      (mul_le_mul_of_nonneg_left hw' hinv)
  have hscale : E g = r • E u := by
    funext x
    simp only [E, Pi.smul_apply, ← integral_smul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    simp only [← mul_smul_comm, u, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  calc
    eLpNorm (E g) (ENNReal.ofReal p) volume =
        eLpNorm (E u) (ENNReal.ofReal p) volume * eLpNorm g ⊤ σ := by
      rw [hscale, eLpNorm_const_smul, Real.enorm_eq_ofReal hr.le,
        ENNReal.ofReal_toReal hg.eLpNorm_ne_top, mul_comm]
    _ ≤ ENNReal.ofReal C * eLpNorm g ⊤ σ := by
      rw [ENNReal.ofReal_natCast]
      exact mul_le_mul_left (hbound u (hg.aestronglyMeasurable.const_smul r⁻¹) hu) _
