import OMAStatements.S_mo_301548

open scoped Quaternion

/-- Replacing `j` by `(u + v i) j` changes its square by the norm of `u + v i`.
On the coefficients of `j` and `i j`, this change has determinant equal to that norm. -/
theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro K _ _ a b u v _hb N hN
  let forward (q : ℍ[K,a,1,b * N]) : ℍ[K,a,1,b] :=
    ⟨q.re, q.imI, u * q.imJ + a * v * q.imK, v * q.imJ + (u + v) * q.imK⟩
  let backward (q : ℍ[K,a,1,b]) : ℍ[K,a,1,b * N] :=
    ⟨q.re, q.imI, ((u + v) * q.imJ - a * v * q.imK) / N,
      (u * q.imK - v * q.imJ) / N⟩
  refine ⟨{
    toFun := forward
    invFun := backward
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_
    map_add' := ?_
    commutes' := ?_ }⟩
  · intro q
    apply QuaternionAlgebra.ext <;> dsimp [forward, backward]
    all_goals
      field_simp [hN]
      dsimp [N]
      ring
  · intro q
    apply QuaternionAlgebra.ext <;> dsimp [forward, backward]
    all_goals
      field_simp [hN]
      dsimp [N]
      ring
  · intro x y
    apply QuaternionAlgebra.ext <;> simp [forward, N] <;> ring
  · intro x y
    apply QuaternionAlgebra.ext <;> simp [forward] <;> ring
  · intro r
    apply QuaternionAlgebra.ext <;> simp [forward]
