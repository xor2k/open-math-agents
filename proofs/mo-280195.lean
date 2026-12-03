import OMAStatements.S_mo_280195

open Polynomial

-- Max Alekseyev's argument uses uniqueness of interpolation at the distinct nodes.
theorem OMA.solution : type_of% @OMA.S_mo_280195.main := by
  intro n _ k t d hd
  let p : Polynomial ℝ := (C k + X) ^ n
  have hdegree : p.natDegree ≤ n := by
    simp [p, add_comm (C k) X]
  have hlt : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hdegree).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hinterp := Lagrange.eq_interpolate hd.injOn hlt
  simpa only [p, Lagrange.interpolate_apply, Lagrange.basis, Lagrange.basisDivisor,
    eval_finsetSum, eval_prod, eval_pow, eval_add, eval_X, eval_C, eval_mul, eval_sub,
    inv_mul_eq_div] using congrArg (eval t) hinterp
