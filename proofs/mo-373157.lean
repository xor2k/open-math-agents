import OMAStatements.S_mo_373157

open scoped BigOperators Classical MonoidAlgebra
open OMA.S_mo_373157

private theorem rowSum_coeff {n : ℕ} (R : Subgroup (Equiv.Perm (Fin n)))
    (h : Equiv.Perm (Fin n)) :
    (rowSum R).coeff h = if h ∈ R then 1 else 0 := by
  classical
  simp only [rowSum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and]

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  classical
  intro n R C g
  nth_rw 1 [rowSum]
  simp only [columnSum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
    one_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single_mul_apply, rowSum_coeff, signedCount]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  simp [rowCount, Finset.filter_filter]
