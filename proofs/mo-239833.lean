import OMAStatements.S_mo_239833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have h_eq : ((a : ℝ) / (q : ℝ)) * (x + q) + b = ((a : ℝ) / (q : ℝ)) * x + b + (a : ℝ) := by
    field_simp [hq']
    ring
  rw [h_eq, Int.fract_add_intCast]
