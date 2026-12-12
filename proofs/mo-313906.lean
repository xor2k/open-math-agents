import OMAStatements.S_mo_313906

open OMA.S_mo_313906

theorem OMA.solution : type_of% @OMA.S_mo_313906.main := by
  intro A _ _ _ _ x y
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    unfold IsSelfAdjoint at hx hy ⊢
    simp only [jmul, star_smul, star_trivial, star_add, star_mul,
      hx, hy, add_comm]
  · unfold jmul
    rw [add_comm]
  · simp only [jmul, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add, mul_assoc,
      add_assoc, add_left_comm, add_comm]
