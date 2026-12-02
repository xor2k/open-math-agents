import OMAStatements.S_mo_63919
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_63919

-- adapted from `lintegral_Ioc_inv_of_pos` in LennonPittel.lennon_pittel_conjecture.R3.H1.lean
private lemma lintegral_sqrt_unit :
    (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt x)) = ENNReal.ofReal (2 / 3) := by
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hi : IntervalIntegrable Real.sqrt volume 0 1 :=
    Real.continuous_sqrt.intervalIntegrable 0 1
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg x),
    ← intervalIntegral.integral_of_le hle]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma mem_slice {a c b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hc : c ∈ Ioc (0 : ℝ) 1) :
    (b ∈ Icc (-1 : ℝ) 1 ∧ b ^ 2 < a * c) ↔
      b ∈ Ioo (-Real.sqrt (a * c)) (Real.sqrt (a * c)) := by
  have hac : 0 ≤ a * c := mul_nonneg ha.1.le hc.1.le
  have hs : Real.sqrt (a * c) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (mul_le_one₀ ha.2 hc.1.le hc.2)
  have hsq : b ^ 2 < a * c ↔ |b| < Real.sqrt (a * c) := by
    rw [← Real.sqrt_lt_sqrt_iff (sq_nonneg b), Real.sqrt_sq_eq_abs]
  rw [hsq, abs_lt]
  exact ⟨And.right, fun hb => ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, hb⟩⟩

-- Each off-diagonal slice has length twice the product of the diagonal square roots.
private lemma volume_slices :
    volume {p : (ℝ × ℝ) × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ∧
      p.2 ∈ Ioo (-Real.sqrt (p.1.1 * p.1.2)) (Real.sqrt (p.1.1 * p.1.2))} =
      ENNReal.ofReal (8 / 9) := by
  let D := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | p.1 ∈ D ∧ p.2 ∈ Ioo (-Real.sqrt (p.1.1 * p.1.2)) (Real.sqrt (p.1.1 * p.1.2))}
  change volume S = _
  have hD : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hS : MeasurableSet S :=
    (hD.preimage measurable_fst).inter
      ((measurableSet_lt (by fun_prop) measurable_snd).inter
        (measurableSet_lt measurable_snd (by fun_prop)))
  have hslice (q : ℝ × ℝ) :
      volume (Prod.mk q ⁻¹' S) =
        D.indicator (fun r => volume (Ioo (-Real.sqrt (r.1 * r.2)) (Real.sqrt (r.1 * r.2)))) q := by
    by_cases hq : q ∈ D
    · rw [indicator_of_mem hq]
      congr 1
      ext b
      simp [S, hq]
    · rw [indicator_of_notMem hq, show Prod.mk q ⁻¹' S = ∅ by
        ext b
        simp [S, hq], measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  simp_rw [hslice]
  rw [lintegral_indicator hD]
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.sqrt x)) := by fun_prop
  calc
    (∫⁻ q in D, volume (Ioo (-Real.sqrt (q.1 * q.2)) (Real.sqrt (q.1 * q.2)))) =
        ∫⁻ q in D, ENNReal.ofReal (2 : ℝ) *
          (ENNReal.ofReal (Real.sqrt q.1) * ENNReal.ofReal (Real.sqrt q.2)) := by
      refine setLIntegral_congr_fun hD fun q hq => ?_
      rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Real.sqrt_mul hq.1.1.le,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ENNReal.ofReal (8 / 9) := by
      have hmul : Measurable (fun q : ℝ × ℝ =>
          ENNReal.ofReal (Real.sqrt q.1) * ENNReal.ofReal (Real.sqrt q.2)) :=
        (hm.comp measurable_fst).mul (hm.comp measurable_snd)
      rw [lintegral_const_mul _ hmul]
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod_mul
        hm.aemeasurable hm.aemeasurable, lintegral_sqrt_unit]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

end OMA.S_mo_63919

theorem OMA.solution : type_of% @OMA.S_mo_63919.main := by
  have hregion :
      {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Icc (-1 : ℝ) 1 ∧ p.1.2 ∈ Icc (-1 : ℝ) 1 ∧
        p.2 ∈ Icc (-1 : ℝ) 1 ∧ 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ^ 2 < p.1.1 * p.1.2} =
      {p : (ℝ × ℝ) × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 ∧
        p.2 ∈ Ioo (-Real.sqrt (p.1.1 * p.1.2)) (Real.sqrt (p.1.1 * p.1.2))} := by
    ext ⟨⟨a, c⟩, b⟩
    constructor
    · rintro ⟨ha, hc, hb, ha₀, hc₀, habc⟩
      exact ⟨⟨⟨ha₀, ha.2⟩, ⟨hc₀, hc.2⟩⟩,
        (OMA.S_mo_63919.mem_slice ⟨ha₀, ha.2⟩ ⟨hc₀, hc.2⟩).mp ⟨hb, habc⟩⟩
    · rintro ⟨⟨ha, hc⟩, hb⟩
      obtain ⟨hb₁, hb₂⟩ := (OMA.S_mo_63919.mem_slice ha hc).mpr hb
      exact ⟨⟨by linarith [ha.1], ha.2⟩, ⟨by linarith [hc.1], hc.2⟩, hb₁, ha.1, hc.1, hb₂⟩
  rw [hregion]
  exact OMA.S_mo_63919.volume_slices
