import OMAStatements.S_mo_288505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288505.main := by
  intro K _ _ m n h
  rw [← Finset.sum_mul_sum]
  rcases Nat.lt_or_ge m n with hm | hm
  · exact mul_eq_zero_of_left (by convert FiniteField.sum_pow_lt_card_sub_one (K := K) (i := m) (by omega)) _
  · exact mul_eq_zero_of_right _ (by convert FiniteField.sum_pow_lt_card_sub_one (K := K) (i := n) (by omega))
