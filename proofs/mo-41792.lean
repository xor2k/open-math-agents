import OMAStatements.S_mo_41792

open MeasureTheory Set
open scoped Topology

namespace OMA

open S_mo_41792

private noncomputable def unitDensity (a : ℝ) : ℝ → ℝ :=
  (Icc a (a + 1)).indicator 1

private theorem density_unitDensity {a : ℝ} (ha : 0 ≤ a) : Density (unitDensity a) := by
  have integrable_mul (p : ℝ → ℝ) (hp : Continuous p) :
      Integrable (fun x => p x * unitDensity a x) := by
    refine ((hp.integrableOn_Icc (a := a) (b := a + 1)).integrable_indicator
      measurableSet_Icc).congr ?_
    exact Filter.Eventually.of_forall fun x => by
      simpa only [unitDensity, Pi.one_apply, mul_one] using
        (indicator_mul_right (Icc a (a + 1)) p 1 (i := x))
  refine ⟨?_, ?_, ?_, ?_, integrable_mul id continuous_id,
    integrable_mul (fun x => x ^ 2) (continuous_id.pow 2)⟩
  · exact fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  · intro x hx
    exact indicator_of_notMem (fun h => (not_le_of_gt (hx.trans_le ha)) h.1) _
  · exact continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  · rw [unitDensity, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le]
    · ring
    · linarith

-- On the integration interval, 2 * t - x ≥ x, so the two support conditions are incompatible.
private theorem transform_unitDensity_eq_zero {a t : ℝ} (ha : 1 < a) (ht : 0 ≤ t) :
    transform (unitDensity 0) (unitDensity a) t = 0 := by
  calc
    transform (unitDensity 0) (unitDensity a) t = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro x hx
      by_cases h : x ∈ Icc a (a + 1)
      · have houtside : 2 * t - x ∉ Icc (0 : ℝ) (0 + 1) := by
          intro hk
          linarith [hx.2, h.1, hk.2]
        simp only [unitDensity, indicator_of_notMem houtside, zero_mul]
      · simp only [unitDensity, indicator_of_notMem h, mul_zero]
    _ = 0 := intervalIntegral.integral_zero

-- The exponential rescaling leaves the integral of x ↦ exp x * g x.
private theorem recover_exponential (g : ℝ → ℝ) (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => Real.exp (2 * s) * transform exponentialKernel g s)
      (Real.exp t * g t) t := by
  have hc : Continuous (fun x => Real.exp x * g x) := Real.continuous_exp.mul hg
  refine (intervalIntegral.integral_hasDerivAt_right (a := 0)
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs₀ : 0 ≤ s := (mem_Ioi.mp hs).le
  rw [transform, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs₀]
  intro x hx
  have hx₀ : 0 ≤ 2 * s - x := by linarith [hx.2]
  change Real.exp (2 * s) * (exponentialKernel (2 * s - x) * g x) = Real.exp x * g x
  rw [exponentialKernel, if_pos hx₀, ← mul_assoc, ← Real.exp_add,
    show 2 * s + -(2 * s - x) = x by ring]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_41792.main := by
  constructor
  · refine ⟨unitDensity 0, unitDensity 2, unitDensity 4,
      density_unitDensity (by norm_num), density_unitDensity (by norm_num),
      density_unitDensity (by norm_num), ?_, ?_⟩
    · intro x hx
      have h₂ : x ∈ Icc (2 : ℝ) (2 + 1) := by
        simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hx
      have h₄ : x ∉ Icc (4 : ℝ) (4 + 1) := by
        intro h
        linarith [hx.2, h.1]
      simpa only [unitDensity, indicator_of_mem h₂, indicator_of_notMem h₄, Pi.one_apply] using
        (one_ne_zero : (1 : ℝ) ≠ 0)
    · intro t ht
      exact ⟨transform_unitDensity_eq_zero (by norm_num) ht,
        transform_unitDensity_eq_zero (by norm_num) ht⟩
  · intro g hg t ht
    exact recover_exponential g hg ht
