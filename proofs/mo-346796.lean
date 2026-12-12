import OMAStatements.S_mo_346796
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular

open scoped InnerProductSpace Real
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_346796.main := by
  intro α t hα ht K j
  let c := t ^ (-(2 * α)⁻¹)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have htc : t * c ^ (2 * α) = 1 := by
    have ha : 2 * α ≠ 0 := by positivity
    unfold c
    rw [← Real.rpow_mul ht.le, neg_mul, inv_mul_cancel₀ ha, Real.rpow_neg_one,
      mul_inv_cancel₀ ht.ne']
  have hscale : ∀ x : EuclideanSpace ℝ (Fin 3),
      K t j x = (c : ℂ) ^ 4 * K 1 j (c • x) := by
    intro x
    let f (s : ℝ) (z ξ : EuclideanSpace ℝ (Fin 3)) :=
      Complex.I * (ξ j : ℂ) *
        Complex.exp (-((s * ‖ξ‖ ^ (2 * α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, z⟫_ℝ : ℂ))
    have hf (η : EuclideanSpace ℝ (Fin 3)) :
        f t x (c • η) = (c : ℂ) * f 1 (c • x) η := by
      have hn : t * ‖c • η‖ ^ (2 * α) = 1 * ‖η‖ ^ (2 * α) := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg η),
          ← mul_assoc, htc]
      have hi : ⟪c • η, x⟫_ℝ = ⟪η, c • x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
      unfold f
      rw [hn, hi, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    have hsub := Measure.integral_comp_smul_of_nonneg volume (f t x) c (hR := hc.le)
    rw [finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow] at hsub
    have hint : (∫ ξ, f t x ξ) = (c : ℂ) ^ 3 * ∫ η, f t x (c • η) := by
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc.ne')),
        one_mul]
    change ((2 * (π : ℂ)) ^ 3)⁻¹ * (∫ ξ, f t x ξ) =
      (c : ℂ) ^ 4 * (((2 * (π : ℂ)) ^ 3)⁻¹ * ∫ η, f 1 (c • x) η)
    rw [hint]
    simp_rw [hf, integral_const_mul]
    ring
  have hnorm (x : EuclideanSpace ℝ (Fin 3)) :
      ‖K t j x‖ = c ^ 4 * ‖K 1 j (c • x)‖ := by
    rw [hscale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hL : (∫ x, ‖K t j x‖) = c * ∫ y, ‖K 1 j y‖ := by
    have hsub := Measure.integral_comp_smul_of_nonneg volume (fun y => ‖K 1 j y‖) c
      (hR := hc.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsub
    simp_rw [hnorm]
    rw [integral_const_mul, hsub, ← mul_assoc, show c ^ 4 = c * c ^ 3 by ring,
      mul_assoc c, mul_inv_cancel₀ (pow_ne_zero 3 hc.ne'), mul_one]
  refine ⟨hscale, hL, ?_⟩
  intro φ M _hM hφ hK1 x hint
  have hKt : Integrable (fun y => ‖K t j y‖) := by
    simp_rw [hnorm]
    exact (hK1.comp_smul hc.ne').const_mul (c ^ 4)
  calc
    ‖∫ y, K t j (x - y) * φ y‖ ≤ ∫ y, ‖K t j (x - y) * φ y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖K t j (x - y)‖ * M := by
      refine integral_mono hint.norm ((hKt.comp_sub_left x).mul_const M) ?_
      intro y
      change ‖K t j (x - y) * φ y‖ ≤ ‖K t j (x - y)‖ * M
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _)
    _ = c * (∫ z, ‖K 1 j z‖) * M := by
      rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖K t j y‖) volume x, hL]
