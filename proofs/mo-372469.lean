import OMAStatements.S_mo_372469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  constructor
  · rw [real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero h h)]
    simp
  · rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg, neg_div,
      div_self (mul_ne_zero h h)]
    simp
