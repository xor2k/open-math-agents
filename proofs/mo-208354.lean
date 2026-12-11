import OMAStatements.S_mo_208354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208354.main) := by
  intro h
  have hx : (MvPolynomial.X 0 : OMA.S_mo_208354.P) ∈ OMA.S_mo_208354.invariants := by
    rw [h]; exact Algebra.subset_adjoin (Or.inl rfl)
  have h2 := hx ![0, 1, 0]
  simp [OMA.S_mo_208354.coadjoint, MvPolynomial.pderiv_X] at h2
