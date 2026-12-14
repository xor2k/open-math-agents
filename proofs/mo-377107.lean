import OMAStatements.S_mo_377107

theorem OMA.solution : type_of% @OMA.S_mo_377107.main := by
  intro n _ K _ _ _
  let e := IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  haveI := IsCyclotomicExtension.isGalois {n} ℚ K
  refine ⟨⟨e⟩, { is_comm := ⟨?_⟩ }⟩
  intro σ τ
  apply e.injective
  rw [map_mul, map_mul, mul_comm]
