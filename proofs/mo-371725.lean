import OMAStatements.S_mo_371725

open OMA.S_mo_371725 Matrix

private lemma trace_fromBlocks' {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

theorem OMA.solution : type_of% @OMA.S_mo_371725.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n R _ RF RG BB1 BB2 D1 D2
    simp only [extCurv, trace_fromBlocks', Matrix.trace_sub]
    ring
  · intro m n R _ RF RG BB1 BB2 D1 D2 hcyc
    simp only [extCurv, splitCurv, trace_fromBlocks', Matrix.trace_sub]
    linear_combination -hcyc
  · intro m n R _ RF RG BB1 BB2 D1 D2
    simp only [extCurv, splitCurv, Matrix.fromBlocks_multiply, trace_fromBlocks']
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub]
    have h1 : Matrix.trace (BB1 * RF) = Matrix.trace (RF * BB1) := Matrix.trace_mul_comm _ _
    have h2 : Matrix.trace (BB2 * RG) = Matrix.trace (RG * BB2) := Matrix.trace_mul_comm _ _
    have h3 : Matrix.trace (D2 * D1) = Matrix.trace (D1 * D2) := Matrix.trace_mul_comm _ _
    rw [h1, h2, h3]
    ring
  · intro m n R _ RF RG
    simp only [extCurv, splitCurv, sub_zero]
