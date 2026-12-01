import OMAStatements.S_arxiv_2602_12718

open scoped TensorProduct

private theorem primitive_eq_zero {R D : Type*} [CommRing R] [CommGroup D]
    (z : MonoidAlgebra R D)
    (hz : Coalgebra.comul (R := R) z = z ⊗ₜ[R] 1 + 1 ⊗ₜ[R] z) : z = 0 := by
  classical
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro d
  let coeffAt : MonoidAlgebra R D →ₗ[R] R :=
    (Finsupp.lapply d).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap
  let diagonalCoeff : MonoidAlgebra R D ⊗[R] MonoidAlgebra R D →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map coeffAt coeffAt)
  have diagonal_tmul (a b : MonoidAlgebra R D) :
      diagonalCoeff (a ⊗ₜ[R] b) = a.coeff d * b.coeff d := by
    change (TensorProduct.lid R R) (TensorProduct.map coeffAt coeffAt (a ⊗ₜ[R] b)) = _
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
    rfl
  have diagonal_comul (a : MonoidAlgebra R D) :
      diagonalCoeff (Coalgebra.comul (R := R) a) = a.coeff d := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single e r =>
        rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
        by_cases h : e = d
        · subst e
          simp [diagonal_tmul]
        · simp [diagonal_tmul, h]
  have h := congrArg diagonalCoeff hz
  rw [map_add, diagonal_comul, diagonal_tmul, diagonal_tmul] at h
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hd : d = 1
  · subst d
    simpa only [MonoidAlgebra.coeff_one_one, mul_one, one_mul, add_eq_left] using h.symm
  · simpa [MonoidAlgebra.one_def, hd, Ne.symm hd] using h

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_12718.main := by
  intro k R D V _ _ _ _ _ _ _ _ f
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change f (SymmetricAlgebra.ι R (R ⊗[k] V) x) =
    Algebra.ofId R (MonoidAlgebra R D)
      (SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι R (R ⊗[k] V) x))
  rw [SymmetricAlgebra.algebraMapInv_ι, map_zero]
  apply primitive_eq_zero
  symm
  simpa only [SymmetricAlgebra.comul_ι, map_add, TensorProduct.map_tmul,
    BialgHom.coe_toLinearMap, map_one] using
    CoalgHomClass.map_comp_comul_apply f (SymmetricAlgebra.ι R (R ⊗[k] V) x)
