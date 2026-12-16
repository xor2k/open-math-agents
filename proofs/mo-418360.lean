import OMAStatements.S_mo_418360

theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ hB₂ hB₄ q
  have hB₂' : ∀ i j, B₂ i j = -OMA.S_mo_418360.jacobi R x i j / 3 := by
    intro i j
    linarith [hB₂ i j]
  have hsq : ∑ i, (B₂ * B₂) i i = OMA.S_mo_418360.sharp R R x / 9 := by
    simp only [Matrix.mul_apply, OMA.S_mo_418360.sharp, hB₂', div_eq_mul_inv,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have htr : 5 * B₄.trace = -(∑ i, (B₂ * B₂) i i) - D.trace / 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, hB₄,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
  constructor <;> intro h <;> linarith
