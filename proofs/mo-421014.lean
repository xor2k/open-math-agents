import OMAStatements.S_mo_421014
import Mathlib

open OMA.S_mo_421014

theorem OMA.solution : type_of% @OMA.S_mo_421014.main := by
  intro n
  have h : riemannZeta (-2 * ((n : ℂ) + 1)) = 0 := by
    convert riemannZeta_neg_two_mul_nat_add_one n using 2 <;> (push_cast; ring)
  rw [h, mul_zero]
