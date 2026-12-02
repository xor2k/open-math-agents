import OMAStatements.S_mo_290324

open scoped BigOperators

namespace OMA.P_mo_290324

open Real MeasureTheory
open OMA.S_mo_290324 (cosineMoment)

private lemma integral_cos_pow_period (d : ℕ) :
    (∫ x in (0 : ℝ)..2 * π, cos x ^ d) = cosineMoment d := by
  have recurrence (n : ℕ) :
      (∫ x in (0 : ℝ)..2 * π, cos x ^ (n + 2)) =
        ((n : ℝ) + 1) / (n + 2) * ∫ x in (0 : ℝ)..2 * π, cos x ^ n := by
    rw [integral_cos_pow]
    simp [sin_two_pi]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · have even_moment (j : ℕ) : cosineMoment (2 * j) =
        2 * π * ∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1) / (2 * i + 2) := by
      have hmod : 2 * j % 2 = 0 := by omega
      have hdiv : 2 * j / 2 = j := by omega
      simp [cosineMoment, hmod, hdiv]
    rw [even_moment]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, recurrence, ih, Finset.prod_range_succ]
      push_cast
      ring
  · rw [cosineMoment, if_neg (by omega : (2 * k + 1) % 2 ≠ 0)]
    induction k with
    | zero => simp [integral_cos, sin_two_pi]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, recurrence, ih, mul_zero]

private noncomputable def sineCoeff (a : ℝ) (i : ℕ) : ℝ :=
  (-1) ^ i * a ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)

private lemma summable_norm_sineCoeff (a : ℝ) :
    Summable (fun i => ‖sineCoeff a i‖) := by
  simpa only [sineCoeff, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using
    (Real.hasSum_sinh |a|).summable

end OMA.P_mo_290324

open OMA.P_mo_290324 in
theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b hb₁ hb₂
  let F (ij : ℕ × ℕ) (x : ℝ) : ℝ :=
    (sineCoeff a ij.1 * (-b) ^ ij.2) * Real.cos x ^ (2 * ij.1 + 1 + ij.2)
  let B (ij : ℕ × ℕ) : ℝ := ‖sineCoeff a ij.1‖ * (-b) ^ ij.2
  have hb : 0 ≤ -b := by linarith
  have hb' : -b < 1 := by linarith
  have hB : Summable B :=
    (summable_norm_sineCoeff a).mul_of_nonneg (summable_geometric_of_lt_one hb hb')
      (fun _ => norm_nonneg _) (fun _ => pow_nonneg hb _)
  have hpoint (x : ℝ) : HasSum (fun ij => F ij x)
      (Real.sin (a * Real.cos x) / (1 + b * Real.cos x)) := by
    have hgeom : ‖(-b) * Real.cos x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb]
      exact (mul_le_of_le_one_right hb (Real.abs_cos_le_one x)).trans_lt hb'
    have hs : HasSum (sineCoeff (a * Real.cos x)) (Real.sin (a * Real.cos x)) :=
      Real.hasSum_sin _
    have hp := hs.mul (hasSum_geometric_of_norm_lt_one hgeom)
      (summable_mul_of_summable_norm (summable_norm_sineCoeff (a * Real.cos x))
        (summable_norm_geometric_of_norm_lt_one hgeom))
    have hterm (ij : ℕ × ℕ) :
        sineCoeff (a * Real.cos x) ij.1 * ((-b) * Real.cos x) ^ ij.2 = F ij x := by
      simp only [sineCoeff, F, mul_pow, pow_add]
      ring
    rw [funext hterm] at hp
    simpa only [div_eq_mul_inv, neg_mul, sub_neg_eq_add] using hp
  have hint : HasSum (fun ij => ∫ x in (0 : ℝ)..2 * Real.pi, F ij x)
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (a * Real.cos x) / (1 + b * Real.cos x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun ij _ => B ij)
      (fun ij => (show Continuous (F ij) by dsimp [F]; fun_prop).aestronglyMeasurable)
      ?_ (Filter.Eventually.of_forall fun _ _ => hB) intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ => hpoint x)
    intro ij
    refine Filter.Eventually.of_forall fun x _ => ?_
    simp only [F, B, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hb]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg hb _))
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x))
  simpa only [F, intervalIntegral.integral_const_mul, integral_cos_pow_period, sineCoeff] using hint
