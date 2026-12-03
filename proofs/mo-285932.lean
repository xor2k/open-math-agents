import OMAStatements.S_mo_285932
import Mathlib

namespace H285932
open MeasureTheory ProbabilityTheory

lemma int01 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ)
    (Z : Ω → ℝ) (hm : Measurable Z) (h01 : ∀ ω, Z ω = 0 ∨ Z ω = 1)
    (hp : P (Z ⁻¹' {1}) = ENNReal.ofReal (1 / k)) : ∫ ω, Z ω ∂P = 1 / k := by
  have hZ : Z = (Z ⁻¹' {1}).indicator 1 := by
    ext ω
    rcases h01 ω with h | h
    · rw [Set.indicator_of_notMem (by simp [h]), h]
    · rw [Set.indicator_of_mem (by simp [h]), h]; rfl
  rw [hZ, integral_indicator_one (hm (measurableSet_singleton 1)), measureReal_def, hp,
    ENNReal.toReal_ofReal (by positivity)]

end H285932

open MeasureTheory ProbabilityTheory H285932 in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hX hY hX01 hY01 hXp hYp hind
  have hb : ∀ (Z : Ω → ℝ), (∀ ω, Z ω = 0 ∨ Z ω = 1) → ∀ ω, ‖Z ω‖ ≤ 1 := by
    intro Z h ω; rcases h ω with h | h <;> simp [h]
  have hint : ∀ i m, Integrable (fun ω => X i ω * Y m ω) P := by
    intro i m
    refine Integrable.of_bound ((hX i).mul (hY m)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    have := hb _ (hX01 i) ω; have := hb _ (hY01 m) ω
    nlinarith [norm_nonneg (X i ω), norm_nonneg (Y m ω)]
  have hterm : ∀ i m, ∫ ω, X i ω * Y m ω ∂P = 1 / k * (1 / k) := by
    intro i m
    have hi : IndepFun (X i) (Y m) P :=
      hind.indepFun (i := Sum.inl i) (j := Sum.inr m) Sum.inl_ne_inr
    rw [hi.integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
      (hY m).aestronglyMeasurable, int01 P k _ (hX i) (hX01 i) (hXp i),
      int01 P k _ (hY m) (hY01 m) (hYp m)]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint _ _))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ _), hterm]
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp
