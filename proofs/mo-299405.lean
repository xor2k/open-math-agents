import OMAStatements.S_mo_299405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hterm : ∀ i, Real.log (OMA.S_mo_299405.density (x i)) =
      -(x i) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)) := by
    intro i
    rw [OMA.S_mo_299405.density, Real.log_div (Real.exp_pos _).ne' hsqrt.ne', Real.log_exp]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  ring
