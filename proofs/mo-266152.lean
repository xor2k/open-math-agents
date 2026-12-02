import OMAStatements.S_mo_266152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hnonneg : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
  have hb_lt : b < Real.sqrt (a ^ 2 + b ^ 2) := by
    by_contra h
    push Not at h
    nlinarith [sq_pos_of_pos ha]
  have ha_lt : a < Real.sqrt (a ^ 2 + b ^ 2) := by
    by_contra h
    push Not at h
    nlinarith [sq_pos_of_pos hb]
  constructor <;> linarith
