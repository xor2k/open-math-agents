import OMAStatements.S_mo_217567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h0 h1
  have hx : x ≠ 0 := h0.ne'
  have hy : 1 - x ≠ 0 := by linarith
  unfold OMA.S_mo_217567.g
  constructor
  · simp only
    rw [show 1 - (1 - x) = x by ring, add_comm]
    rw [show (2 * (1 - x) * x) = 2 * x * (1 - x) by ring]
  · simp only
    field_simp
    ring
