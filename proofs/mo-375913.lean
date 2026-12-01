import OMAStatements.S_mo_375913

theorem OMA.solution : type_of% @OMA.S_mo_375913.main := by
  intro k n _ hn hsq
  have htuples :
      {f : Fin k → ℕ | ∏ i, f i = n} = (Nat.finMulAntidiag k n : Set (Fin k → ℕ)) := by
    ext f
    simp [hn.ne']
  rw [htuples, Set.ncard_coe_finset, Nat.card_finMulAntidiag_of_squarefree hsq,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
