import OMAStatements.S_mo_157133
import Mathlib

namespace OMA.P_mo_157133

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

private abbrev State := Fin 1 → ℝ≥0

private def height (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private def point (n : ℕ) : State := fun _ => height n

-- The mass at height n + 1 tends to zero while its contribution to the cubic moment is one.
private noncomputable def weight (n : ℕ) : ℝ≥0 := (height n ^ 3)⁻¹

private lemma weight_le_one (n : ℕ) : weight n ≤ 1 := by
  apply inv_le_one_of_one_le₀
  apply one_le_pow₀
  exact le_add_of_nonneg_left (show 0 ≤ (n : ℝ≥0) by positivity)

private noncomputable def mixture (n : ℕ) : ProbabilityMeasure State := by
  refine ⟨(1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (point n), ⟨?_⟩⟩
  simp only [Measure.add_apply, Measure.coe_nnreal_smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.coe_add, tsub_add_cancel_of_le (weight_le_one n), ENNReal.coe_one]

private noncomputable def limitMeasure : ProbabilityMeasure State :=
  ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

private lemma integrable_scaled_dirac (f : State → ℝ) (x : State) (w : ℝ≥0) :
    Integrable f (w • Measure.dirac x) :=
  (integrable_dirac (a := x) (f := f) (by simp)).smul_measure_nnreal

private lemma integrable_mixture (n : ℕ) (f : State → ℝ) :
    Integrable f (mixture n : Measure State) :=
  (integrable_scaled_dirac f 0 (1 - weight n)).add_measure
    (integrable_scaled_dirac f (point n) (weight n))

private lemma integral_mixture (n : ℕ) (f : State → ℝ) :
    (∫ x, f x ∂(mixture n : Measure State)) =
      (1 - (weight n : ℝ)) * f 0 + (weight n : ℝ) * f (point n) := by
  change (∫ x, f x ∂((1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (point n))) = _
  rw [integral_add_measure (integrable_scaled_dirac f 0 (1 - weight n))
    (integrable_scaled_dirac f (point n) (weight n))]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_sub (weight_le_one n), NNReal.coe_one]

private lemma grid_support (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂(mixture n : Measure State), ∀ i, ω i ∈ OMA.S_mo_157133.gridU n := by
  change ∀ᵐ ω ∂((1 - weight n) • Measure.dirac 0 + weight n • Measure.dirac (point n)), _
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    simp only [ae_dirac_eq, eventually_pure]
    intro i
    exact ⟨0, by simp⟩
  · apply Measure.ae_smul_measure
    simp only [ae_dirac_eq, eventually_pure]
    intro i
    have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact ⟨(n + 1) * n, by simp [point, height, Nat.cast_mul, Nat.cast_add, hn']⟩

private lemma tendsto_mixture : Tendsto mixture atTop (𝓝 limitMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hHeight : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hWeight : Tendsto (fun n => (weight n : ℝ)) atTop (𝓝 0) := by
    simpa [weight, height, Function.comp_def] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        ((tendsto_pow_atTop (n := 3) (by decide)).comp hHeight)
  have hError : Tendsto (fun n => (weight n : ℝ) * (f (point n) - f 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (weight n : ℝ) * (‖f‖ + ‖f‖)) ?_ ?_
    · intro n
      rw [norm_mul, Real.norm_of_nonneg (weight n).coe_nonneg]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)))
        (weight n).coe_nonneg
    · simpa only [zero_mul] using hWeight.mul_const (‖f‖ + ‖f‖)
  change Tendsto _ _ (𝓝 (∫ x, f x ∂Measure.dirac 0))
  simp only [integral_mixture, integral_dirac]
  have hSum := (tendsto_const_nhds (x := f 0)).add hError
  simp only [add_zero] at hSum
  convert hSum using 1
  funext n
  ring

private def cubic (x : ℝ≥0) : ℝ := (x : ℝ) ^ (3 : ℕ)

private lemma cubic_moment (n : ℕ) (i : Fin 1) :
    (∫ ω, cubic (ω i) ∂(mixture n : Measure State)) = 1 := by
  rw [integral_mixture]
  change (1 - (weight n : ℝ)) * (0 : ℝ) ^ 3 +
    (weight n : ℝ) * (height n : ℝ) ^ 3 = 1
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_add]
  simpa only [weight, NNReal.coe_inv, NNReal.coe_pow] using
    (inv_mul_cancel₀ (show (height n : ℝ) ^ (3 : ℕ) ≠ 0 by
      unfold height
      push_cast
      positivity))

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  have hConclusion := h 1 (by decide) 3 (by norm_num) mixture limitMeasure
    (fun n hn => ⟨grid_support n hn, integrable_mixture n _⟩) tendsto_mixture
    (by intro k hk; omega)
    (by
      refine ⟨1, fun n _ => ?_⟩
      simp only [Real.rpow_ofNat]
      exact (cubic_moment n _).le)
    cubic (NNReal.continuous_coe.pow 3)
    (by
      refine ⟨1, fun x => ?_⟩
      rw [one_mul, Real.rpow_ofNat, cubic, abs_of_nonneg (by positivity)]
      linarith)
  simp only [cubic_moment] at hConclusion
  change Tendsto (fun _ : ℕ => (1 : ℝ)) atTop
    (𝓝 (∫ ω, cubic (ω (0 : Fin 1)) ∂Measure.dirac (0 : State))) at hConclusion
  simp only [integral_dirac, Pi.zero_apply, cubic, NNReal.coe_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    at hConclusion
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hConclusion)

end OMA.P_mo_157133

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := OMA.P_mo_157133.disproof_aux
