import OMAStatements.S_mo_423769
open OMA.S_mo_423769

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : j ≤ i
  · simp only [if_pos h, div_eq_mul_inv]
    ring
  · simp [h]
