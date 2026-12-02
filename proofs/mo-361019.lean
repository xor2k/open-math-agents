import OMAStatements.S_mo_361019

open OMA.S_mo_361019 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  let P : Plane R := X 0 + C a * X 1 ^ 2
  refine ⟨P, X 1 + C b * P ^ 2, rfl, rfl, ?_⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hP : pderiv 0 P = 1 := by
    simp only [P, map_add, pderiv_X_self, pderiv_X_of_ne h10, pderiv_C_mul,
      pderiv_pow, mul_zero, add_zero]
  simp only [jacobian, map_add, pderiv_X_self, pderiv_X_of_ne h10, pderiv_C_mul,
    pderiv_pow, hP, map_one]
  ring
