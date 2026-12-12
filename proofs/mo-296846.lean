import OMAStatements.S_mo_296846

namespace OMA.S_mo_296846.Helper

open MeasureTheory

lemma bound_norm_mul_pow (g : ℝ → ℂ) (B : ℝ)
    (hsupp : ∀ ξ : ℝ, B < |ξ| → g ξ = 0) (k : ℕ) (ξ : ℝ) :
    ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖ ≤ B ^ k * ‖g ξ‖ := by
  by_cases hξ : |ξ| ≤ B
  · rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg ξ) hξ k) (norm_nonneg (g ξ))
  · have hlt : B < |ξ| := lt_of_not_ge hξ
    rw [hsupp ξ hlt, mul_zero, norm_zero, mul_zero]

end OMA.S_mo_296846.Helper

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_296846.main := by
  intro g B _ hg hsupp k
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) := by
    have hc : Continuous (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k) :=
      (continuous_const.mul Complex.continuous_ofReal).pow k
    exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hbound : ∀ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖ ≤ B ^ k * ‖g ξ‖ :=
    OMA.S_mo_296846.Helper.bound_norm_mul_pow g B hsupp k
  have hdom : Integrable (fun ξ : ℝ => B ^ k * ‖g ξ‖) := hg.norm.const_mul (B ^ k)
  have hint : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) :=
    Integrable.mono' hdom hmeas (Filter.Eventually.of_forall hbound)
  refine ⟨hint, ?_⟩
  calc ∫ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖
      ≤ ∫ ξ : ℝ, B ^ k * ‖g ξ‖ := integral_mono hint.norm hdom hbound
    _ = B ^ k * ∫ ξ : ℝ, ‖g ξ‖ := integral_const_mul (B ^ k) _
