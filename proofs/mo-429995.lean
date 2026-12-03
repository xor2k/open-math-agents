import OMAStatements.S_mo_429995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q hQP k
  rw [Matrix.trace_mul_comm (P * A ^ k) Q, ← mul_assoc, hQP, one_mul]
