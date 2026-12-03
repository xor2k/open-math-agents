import OMAStatements.S_mo_321849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  intro I x
  constructor
  · intro hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    have hdeg := Polynomial.natDegree_le_of_dvd hx Polynomial.X_ne_zero
    simp at hdeg
  · change (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
