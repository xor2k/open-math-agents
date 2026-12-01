import OMAStatements.S_mo_182256

open Matrix Set OMA.S_mo_182256

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  have image_mul (A B : Matrix (Fin d) (Fin d) ℝ) :
      rowSimplex (A * B) = B.vecMulLinear '' rowSimplex A := by
    have rows : (A * B).row = B.vecMulLinear ∘ A.row :=
      funext (mul_apply_eq_vecMul A B)
    unfold rowSimplex
    rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp, rows]
  refine ⟨image_mul M N, ?_, ?_⟩
  · intro u v
    rw [vecMulLinear_apply, vecMulLinear_apply, dotProduct_vecMul_transpose, dotProduct_comm]
  · intro hdet
    have hunit := isUnit_iff_ne_zero.mpr hdet
    constructor
    · rw [← image_mul, M.mul_nonsing_inv hunit]
    · intro i
      change (M⁻¹ * M).row i = _
      rw [M.nonsing_inv_mul hunit]
