import OMAStatements.S_mo_82118
import Mathlib

open MeasureTheory
open scoped NNReal

private lemma abs_response_le_one (second : Bool) {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    |OMA.S_mo_82118.response second r γ m| ≤ 1 := by
  by_cases hm : m = 0
  · simp [OMA.S_mo_82118.response, hm]
  · unfold OMA.S_mo_82118.response
    rw [if_neg hm]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hexp_arg : 0 ≤ ((m : ℝ) + 1) / m * r := by positivity
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
      Real.one_le_rpow (by norm_num) hexp_arg
    have hz_arg : -((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr h2)) hγ.le
    set z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)
    have hz_nonneg : 0 ≤ z := (Real.exp_pos _).le
    have hz_le_one : z ≤ 1 := Real.exp_le_one_iff.mpr hz_arg
    set w := (m : ℝ) / ((m : ℝ) + 1)
    have hw_nonneg : 0 ≤ w := by positivity
    have hw_le_one : w ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    cases second
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_nonneg (mul_nonneg hw_nonneg hz_nonneg)]
      exact mul_le_one₀ hw_le_one hz_nonneg hz_le_one
    · simp only [↓reduceIte]
      have hz_pow_le : z ^ m ≤ z ^ (m - 1) :=
        pow_le_pow_of_le_one hz_nonneg hz_le_one (Nat.sub_le m 1)
      have hz_pow_nonneg : 0 ≤ z ^ m := pow_nonneg hz_nonneg m
      have hz_pow_le_one : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz_nonneg hz_le_one
      have hdiff_nonneg : 0 ≤ z ^ (m - 1) - z ^ m := sub_nonneg.mpr hz_pow_le
      have hdiff_le_one : z ^ (m - 1) - z ^ m ≤ 1 := by linarith
      rw [abs_of_nonneg (mul_nonneg hw_nonneg hdiff_nonneg)]
      exact mul_le_one₀ hw_le_one hdiff_nonneg hdiff_le_one

theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A
  have hint : ∫ m, OMA.S_mo_82118.response second r γ m ∂(PMF.binomial p hp n).toMeasure =
      ∑ m : Fin (n + 1), OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m := by
    rw [integral_fintype (hf := Integrable.of_finite)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp [OMA.S_mo_82118.weight, Measure.real_def]
  have hw_nonneg : ∀ m : Fin (n + 1), 0 ≤ OMA.S_mo_82118.weight n p hp m :=
    fun _ => ENNReal.toReal_nonneg
  refine ⟨hint, ?_⟩
  rw [hint, ← Finset.sum_add_sum_compl A (fun m => OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m)]
  rw [add_sub_cancel_left]
  calc |∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m|
      ≤ ∑ m ∈ Aᶜ, |OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m * |OMA.S_mo_82118.response second r γ m| := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [abs_mul, abs_of_nonneg (hw_nonneg m)]
    _ ≤ ∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m * 1 := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_left (abs_response_le_one second hr hγ m) (hw_nonneg m)
    _ = ∑ m ∈ Aᶜ, OMA.S_mo_82118.weight n p hp m := by simp
