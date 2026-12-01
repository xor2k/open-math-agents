import OMAStatements.S_mo_290855

open OMA.S_mo_290855 Matrix

-- Right multiplication by (0, 1) sends (a, b) to (-b, a), so the four
-- projected real parts give the four pairings between the two columns.
private theorem octGram_eq (x y : Oct) : octGram x y = (columns x)ᵀ * columns y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octGram, polar, P, octJ, octMul, octStar, columns, coeff, Matrix.mul_apply,
      Fin.sum_univ_succ, Quaternion.re_mul] <;> ring

private theorem block_sub {m n p q : Type}
    (A A' : Matrix m p ℝ) (B B' : Matrix m q ℝ) (C C' : Matrix n p ℝ)
    (D D' : Matrix n q ℝ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem OMA.solution : type_of% @OMA.S_mo_290855.main := by
  intro x y z
  -- The inner commutator is block diagonal, so the outer one is off-diagonal.
  simp only [octGram_eq, OMA.S_mo_290855.comm, tangent, fromBlocks_multiply, block_sub,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_zero, sub_self, fromBlocks_inj,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    transpose_add, transpose_sub, transpose_mul, transpose_transpose, eq_self, and_true, true_and]
  constructor <;> abel
