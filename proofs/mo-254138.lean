import OMAStatements.S_mo_254138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have h : 2 * max (x (k + 1) - x k) 0 = |x (k + 1) - x k| + (x (k + 1) - x k) := by
      cases le_total (x (k + 1) - x k) 0 with
      | inl hle =>
        rw [max_eq_right hle, abs_of_nonpos hle]
        ring
      | inr hge =>
        rw [max_eq_left hge, abs_of_nonneg hge]
        ring
    linarith
