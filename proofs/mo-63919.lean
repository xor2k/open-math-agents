import OMAStatements.S_mo_63919
import Mathlib

open MeasureTheory Set

namespace Aux63919

lemma sqint : ∫ x in (0:ℝ)..1, Real.sqrt x = 2 / 3 := by
  have := integral_rpow (a := 0) (b := 1) (r := (1/2 : ℝ)) (Or.inl (by norm_num))
  simp only [Real.sqrt_eq_rpow]
  rw [this]
  norm_num

end Aux63919

theorem OMA.solution : type_of% @OMA.S_mo_63919.main := by
  set S := {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      p.1.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ^ 2 < p.1.1 * p.1.2} with hS
  have hmeas : MeasurableSet S := by
    simp only [hS, Set.mem_Icc]
    measurability
  have h1 : volume S = ∫⁻ x : ℝ × ℝ, volume (Prod.mk x ⁻¹' S) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ × ℝ, volume (Prod.mk x ⁻¹' S) =
      (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (x.1 * x.2))) x := by
    rintro ⟨a, c⟩
    by_cases hx : (a, c) ∈ Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 1
    · rw [Set.indicator_of_mem hx]
      obtain ⟨⟨ha0, ha1⟩, hc0, hc1⟩ := hx
      have hac1 : a * c ≤ 1 := by nlinarith
      have hsq1 : Real.sqrt (a * c) ≤ 1 := Real.sqrt_le_one.mpr hac1
      have : Prod.mk (a, c) ⁻¹' S = Ioo (-Real.sqrt (a * c)) (Real.sqrt (a * c)) := by
        ext b
        simp only [hS, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Ioo]
        have key : b ^ 2 < a * c ↔ |b| < Real.sqrt (a * c) := by
          rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt_sqrt_iff (sq_nonneg _)]
        rw [key, abs_lt]
        constructor
        · rintro ⟨-, -, -, -, -, h⟩; exact h
        · intro h
          exact ⟨⟨by linarith, ha1⟩, ⟨by linarith, hc1⟩, ⟨by linarith [h.1], by linarith [h.2]⟩, ha0, hc0, h⟩
      rw [this, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk (a, c) ⁻¹' S = ∅ := by
        ext b
        simp only [hS, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨-, ha1⟩, ⟨-, hc1⟩, -, ha0, hc0, -⟩
        exact hx ⟨⟨ha0, ha1⟩, hc0, hc1⟩
      rw [this]; simp
  rw [h1]
  simp_rw [hslice]
  rw [Measure.volume_eq_prod, lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
  have hI : ∫⁻ c in Ioc (0:ℝ) 1, ENNReal.ofReal (Real.sqrt c) = ENNReal.ofReal (2 / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Real.continuous_sqrt.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall (fun c => Real.sqrt_nonneg c))]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact Aux63919.sqint
  rw [← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  have hinner : ∀ a ∈ Ioc (0:ℝ) 1, ∫⁻ c in Ioc (0:ℝ) 1, ENNReal.ofReal (2 * Real.sqrt (a * c))
      = ENNReal.ofReal (2 * Real.sqrt a) * ENNReal.ofReal (2 / 3) := by
    intro a ha
    rw [← hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr (fun c => ?_)
    rw [Real.sqrt_mul ha.1.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun a ha => hinner a ha)]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∀ a : ℝ, ENNReal.ofReal (2 * Real.sqrt a) = ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt a) :=
    fun a => ENNReal.ofReal_mul (by norm_num)
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num
