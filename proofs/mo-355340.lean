import OMAStatements.S_mo_355340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot]
  exact (LinearMap.not_hasEigenvalue_zero_tfae (Matrix.toLin' A)).out 0 4
