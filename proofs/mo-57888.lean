import OMAStatements.S_mo_57888

theorem OMA.solution : type_of% @OMA.S_mo_57888.main := by
  intro n k U v i j
  have hU : U.1.conjTranspose * U.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.UnitaryGroup.star_mul_self U
  change dotProduct (star (U.1.mulVec (v i))) (U.1.mulVec (v j)) =
    dotProduct (star (v i)) (v j)
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hU, Matrix.one_mulVec]
