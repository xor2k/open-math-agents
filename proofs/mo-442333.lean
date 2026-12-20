import OMAStatements.S_mo_442333

theorem OMA.solution : type_of% @OMA.S_mo_442333.main := by
  intro k _ _ d hd B _ _ D
  have coeff (i j t : Fin d) :
      D.basis.coord t (D.basis i * D.basis j) = D.Φ i j t := by
    rw [D.mult_table]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i l
    rw [← coeff, D.basis_zero, one_mul]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  · intro i l
    rw [← coeff, D.basis_zero, mul_one]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  · intro i j l
    rw [← coeff, mul_comm, coeff]
  · intro i j l t
    have h := congrArg (D.basis.coord t) (mul_assoc (D.basis i) (D.basis j) (D.basis l))
    rw [D.mult_table i j, D.mult_table j l, Finset.sum_mul, Finset.mul_sum] at h
    simpa only [smul_mul_assoc, mul_smul_comm, map_sum, map_smul, coeff, smul_eq_mul] using h
  · intro i j
    rw [D.mult_table]
    simp [D.τ_basis]
