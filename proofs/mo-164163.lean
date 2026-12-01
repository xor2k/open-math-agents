import OMAStatements.S_mo_164163

open Matrix
open scoped BigOperators Matrix

private theorem blockDiagonal_mulVec_slice {n k : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (x : Fin n × Fin k → ℝ)
    (i : Fin n) (t : Fin k) :
    (blockDiagonal M *ᵥ x) (i, t) = (M t *ᵥ fun j => x (j, t)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, blockDiagonal_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

/-- A block-diagonal quadratic form is the sum of its block quadratic forms,
and a nonzero vector has a nonzero component in some block.
adapted from `quad_blk` in proofs/mo-476806.lean
adapted from `blk_pd` in proofs/mo-476806.lean -/
private theorem blockDiagonal_posDef {n k : ℕ}
    (M : Fin k → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ t, (M t).PosDef) :
    (blockDiagonal M).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold IsHermitian
    rw [blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun t => (hM t).isHermitian.eq)
  · intro x hx
    let slice (t : Fin k) (i : Fin n) := x (i, t)
    have hsum : star x ⬝ᵥ (blockDiagonal M *ᵥ x) =
        ∑ t, star (slice t) ⬝ᵥ (M t *ᵥ slice t) := by
      simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_slice,
        Pi.star_apply, slice]
    have hslice : ∃ t, slice t ≠ 0 := by
      by_contra! h
      apply hx
      funext ⟨i, t⟩
      exact congrFun (h t) i
    obtain ⟨t, ht⟩ := hslice
    rw [hsum]
    exact Finset.sum_pos' (fun s _ => (hM s).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨t, Finset.mem_univ t, (hM t).dotProduct_mulVec_pos ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_164163.main := by
  intro n k m Q B hQ hB A D S
  have hD : D.PosDef := blockDiagonal_posDef _ fun _ => hQ.inv
  refine ⟨?_, ?_, ?_⟩
  · simpa only [S, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hD.conjTranspose_mul_mul_same hB
  · intro v
    have hsolve (x : Fin n × Fin k → ℝ) : D *ᵥ x = S_mo_164163.solveBlock Q x := by
      funext ⟨i, t⟩
      exact blockDiagonal_mulVec_slice (fun _ => Q⁻¹) x i t
    change (B * D * Bᵀ) *ᵥ v = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, hsolve]
  · have hdet : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
    have hAD : A * D = 1 := by
      simp only [A, D, ← blockDiagonal_mul, mul_nonsing_inv Q hdet]
      exact blockDiagonal_one
    have hDA : D * A = 1 := by
      simp only [A, D, ← blockDiagonal_mul, nonsing_inv_mul Q hdet]
      exact blockDiagonal_one
    let : Invertible A := ⟨D, hDA, hAD⟩
    have hinv : ⅟A = D := rfl
    simpa only [hinv, zero_sub, S] using
      fromBlocks_eq_of_invertible₁₁ A Bᵀ B (0 : Matrix (Fin m) (Fin m) ℝ)
