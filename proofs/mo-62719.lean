import OMAStatements.S_mo_62719

open Matrix

-- adapted from `hadamard_quad_eq` in proofs/mo-100387.lean
private lemma pullback_quadratic_form {m : Type*} [Fintype m]
    (A g : Matrix m m ℝ) (v : m → ℝ) :
    v ⬝ᵥ ((Aᵀ * g * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (g *ᵥ (A *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  exact dotProduct_comm _ _

theorem OMA.solution : type_of% @OMA.S_mo_62719.main := by
  intro n g J hg hJ _ c
  have hgT : gᵀ = g := (isHermitian_iff_isSymm.mp hg.isHermitian).eq
  have hsym : (g + c • (g * J - J * g)).IsHermitian := by
    apply isHermitian_iff_isSymm.mpr
    change (g + c • (g * J - J * g))ᵀ = g + c • (g * J - J * g)
    simp only [transpose_add, transpose_smul, transpose_sub, transpose_mul, hgT, hJ,
      neg_mul, mul_neg]
    abel_nf
  have hfactor :
      (1 + c • J)ᵀ * g * (1 + c • J) - (c • J)ᵀ * g * (c • J) =
        g + c • (g * J - J * g) := by
    simp only [transpose_add, transpose_one, transpose_smul, hJ, smul_neg,
      add_mul, mul_add, one_mul, mul_one, neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel_nf
  rw [posDef_iff_dotProduct_mulVec, and_iff_right hsym]
  simp only [star_trivial]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [← hfactor, sub_mulVec, dotProduct_sub, pullback_quadratic_form,
    pullback_quadratic_form, sub_pos]
