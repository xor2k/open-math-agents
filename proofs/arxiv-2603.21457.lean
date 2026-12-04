import OMAStatements.S_arxiv_2603_21457
open OMA.S_arxiv_2603_21457
open Matrix
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_21457.main := by
  intro N H Dp Dm a b E L hH hpair hneg H₂ C P Q
  let B : Matrix (Fin (N + 1) ⊕ Fin (N + 1)) (Fin (N + 1) ⊕ Fin (N + 1)) ℝ :=
    fromBlocks (-E) L L (-E)
  have hE : Eᵀ = E := by
    simp only [E, endpoint, transpose_sub, transpose_single]
  have hL : Lᵀ = -L := by
    simp only [L, endpoint, transpose_sub, transpose_single, neg_sub]
  have hH₂ : H₂ᵀ = H₂ := by
    have hHt : Hᵀ = H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hH.isHermitian.eq
    simp only [H₂, twoBlocks, fromBlocks_transpose, transpose_zero, hHt]
  have hdet : IsUnit H₂.det := by
    rw [show H₂.det = H.det * H.det from det_fromBlocks_zero₂₁ H 0 H]
    exact ((isUnit_iff_isUnit_det H).mp hH.isUnit).mul
      ((isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hHC : H₂ * C = (1 / 2 : ℝ) • B := by
    change H₂ * ((1 / 2 : ℝ) • (H₂⁻¹ * B)) = _
    rw [Matrix.mul_smul, ← mul_assoc, mul_nonsing_inv H₂ hdet, one_mul]
  have hCH : Cᵀ * H₂ = (1 / 2 : ℝ) • Bᵀ := by
    simpa only [transpose_mul, transpose_smul, hH₂] using congrArg Matrix.transpose hHC
  have hB : (1 / 2 : ℝ) • (Bᵀ + B) = -(twoBlocks E) := by
    dsimp only [B, twoBlocks]
    rw [fromBlocks_transpose, transpose_neg, hE, hL, fromBlocks_add,
      fromBlocks_smul, fromBlocks_neg]
    have hhalf : (1 / 2 : ℝ) • (-E + -E) = -E := by
      rw [← two_smul ℝ (-E), smul_smul]
      norm_num
    simp only [hhalf, neg_add_cancel, smul_zero, neg_zero]
  have hlocal : (twoBlocks Dp)ᵀ * H₂ + H₂ * twoBlocks Dm = twoBlocks E := by
    simp only [H₂, twoBlocks, fromBlocks_transpose, transpose_zero,
      fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add, fromBlocks_add, hpair]
  have hglobal : Pᵀ * H₂ + H₂ * Q = 0 := by
    change (twoBlocks Dp + C)ᵀ * H₂ + H₂ * (twoBlocks Dm + C) = 0
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hlocal, hCH, hHC,
      ← smul_add, hB, add_neg_cancel]
  constructor
  · intro u v
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← dotProduct_add, ← add_mulVec, hglobal, zero_mulVec, dotProduct_zero]
  · intro u
    dsimp only
    have hcancel : P - Q = twoBlocks Dp - twoBlocks Dm := by
      change twoBlocks Dp + C - (twoBlocks Dm + C) = _
      exact add_sub_add_right_eq_sub _ _ _
    constructor
    · rw [hcancel]
    · have hdiff : twoBlocks Dp - twoBlocks Dm = twoBlocks (Dp - Dm) := by
        simp only [twoBlocks, sub_eq_add_neg, fromBlocks_neg, neg_zero, fromBlocks_add, add_zero]
      have hprod : H₂ * twoBlocks (Dp - Dm) = twoBlocks (H * (Dp - Dm)) := by
        simp only [H₂, twoBlocks, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
      rw [hdiff, mulVec_mulVec, hprod]
      simp only [twoBlocks, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
      unfold dotProduct
      rw [Fintype.sum_sum_type]
      exact add_nonpos (hneg (u ∘ Sum.inl)) (hneg (u ∘ Sum.inr))
