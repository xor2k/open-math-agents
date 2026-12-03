import OMAStatements.S_mo_81250
import Mathlib

private lemma sq_clip_le (x y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (min 1 (max 0 x) - x) ^ 2 ≤ (y - x) ^ 2 := by
  by_cases hx0 : x ≤ 0
  · rw [max_eq_left hx0, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 : 0 ≤ -x := by linarith
    have h2 : -x ≤ y - x := by linarith
    nlinarith
  · have hx0' : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : x ≤ 1
    · rw [max_eq_right hx0'.le, min_eq_right hx1, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hx1' : 1 < x := lt_of_not_ge hx1
      rw [max_eq_right hx0'.le, min_eq_left hx1'.le]
      have h1 : 0 ≤ x - 1 := by linarith
      have h2 : x - 1 ≤ x - y := by linarith
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min (by norm_num) (le_max_left 0 (a i)), min_le_left _ _⟩, ?_⟩
  intro f hf
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (sq_clip_le (a i) (f i) (hf i).1 (hf i).2) (hw i)
