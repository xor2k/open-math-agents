import OMAStatements.S_mo_225490

open scoped Matrix.Norms.L2Operator

open Matrix OMA.S_mo_225490

-- The operator-norm estimate by squaring the vector norms is adapted from `op_le_flatten` in proofs/mo-271853.lean.
private lemma blockDiagonal_norm_le {r n : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    ‖Matrix.blockDiagonal (fun _ : Fin n => B)‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def (Matrix.blockDiagonal (fun _ : Fin n => B))]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖WithLp.toLp 2 (Matrix.blockDiagonal (fun _ : Fin n => B) *ᵥ WithLp.ofLp v)‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have mulVec_block (i : Fin r) (k : Fin n) :
      (Matrix.blockDiagonal (fun _ : Fin n => B) *ᵥ WithLp.ofLp v) (i, k) =
        (B *ᵥ fun j => v (j, k)) i := by
    simp [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
      Matrix.blockDiagonal_apply, ite_mul]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq v,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simp only [mulVec_block]
  let vBlock : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun j => v (j, k))
  have bound := pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec vBlock) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq vBlock] at bound
  exact bound

private lemma traceFree_blockDiagonal {r n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    traceFree (Matrix.blockDiagonal (fun _ : Fin n => A)) =
      Matrix.blockDiagonal (fun _ : Fin n => traceFree A) := by
  have mean_eq : (Matrix.blockDiagonal (fun _ : Fin n => A)).trace /
      (Fintype.card (Fin r × Fin n) : ℂ) = A.trace / Fintype.card (Fin r) := by
    simp only [Matrix.trace_blockDiagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    rw [mul_comm (r : ℂ) (n : ℂ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')]
  unfold traceFree
  rw [mean_eq]
  change _ = Matrix.blockDiagonal ((fun _ : Fin n => A) -
    (A.trace / Fintype.card (Fin r)) • (1 : Fin n → Matrix (Fin r) (Fin r) ℂ))
  rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one]

theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n _ hn A
  rw [traceFree_blockDiagonal hn]
  exact blockDiagonal_norm_le _
