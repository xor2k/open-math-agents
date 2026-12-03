import OMAStatements.S_mo_438422
import Mathlib

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hpi : 0 < 4 * Real.pi * t := by positivity
  have hsqrt_pos : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hpi)
  have hG_pos : 0 < G t (x + y) := by
    unfold G
    exact mul_pos hsqrt_pos (Real.exp_pos _)
  have hexp_le : Real.exp (-((x + y) ^ 2) / (4 * t)) ≤ Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_pos hx hy]
  have hG_le : G t (x + y) ≤ G t (x - y) := by
    unfold G
    exact mul_le_mul_of_nonneg_left hexp_le hsqrt_pos.le
  exact ⟨sub_nonneg.mpr hG_le, sub_lt_self _ hG_pos⟩
