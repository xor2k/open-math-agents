import OMAStatements.S_mo_366526

/-!
# Cartan matrix of a highest weight block from BGG reciprocity

Source: https://mathoverflow.net/questions/366526
Credit: @Kay0k1

The post asks about software and literature for quivers and relations of blocks of category O.
Main proves only the numerical shadow of such a quiver algebra: if D is the unitriangular
decomposition matrix of Verma modules, the Cartan matrix C = D^T D given by BGG reciprocity is
symmetric, has determinant 1 and is positive definite over the integers.
Scope: pure integer linear algebra; no category O, no quiver, no relations, and none of the three
questions (implementation, coefficients 0 and plus-minus 1, types B3 and C3) is answered.
Weak fit, flagged for coordinator hold.
-/

open OMA.S_mo_366526
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_366526.main := by
  intro n D hT hd
  have hdet : D.det = 1 := by
    rw [Matrix.det_of_upperTriangular (show D.BlockTriangular id from fun i j h => hT i j h)]
    simp [hd]
  refine ⟨by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
    by rw [Matrix.det_mul, Matrix.det_transpose, hdet]; norm_num, ?_⟩
  intro v hv
  have hw : D *ᵥ v ≠ 0 := fun h =>
    hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; norm_num) h)
  have e : v ⬝ᵥ ((Dᵀ * D) *ᵥ v) = (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [e]
  have h0 : 0 ≤ (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h0 fun h => hw (dotProduct_self_eq_zero.mp h.symm)
