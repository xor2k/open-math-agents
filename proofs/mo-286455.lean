import OMAStatements.S_mo_286455

namespace OMA.SchurAux

private theorem cancel_factors {G : Type*} [Monoid G] {a b c x y z : G}
    (hc : c * x = 1) (hb : b * y = 1) (ha : a * z = 1) :
    (a * b * c) * (x * y * z) = 1 := by
  calc
    (a * b * c) * (x * y * z) = a * (b * ((c * x) * y)) * z := by
      simp only [mul_assoc]
    _ = 1 := by rw [hc, one_mul, hb, mul_one, ha]

open Matrix in
private theorem block_inverse {R m n : Type} [Ring R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A A' : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D S' : Matrix n n R)
    (hA : A * A' = 1) (hA' : A' * A = 1)
    (hS : (D - C * A' * B) * S' = 1) (hS' : S' * (D - C * A' * B) = 1) :
    ∃ M' : Matrix (m ⊕ n) (m ⊕ n) R,
      fromBlocks A B C D * M' = 1 ∧ M' * fromBlocks A B C D = 1 ∧
        toBlocks₂₂ M' = S' := by
  let S := D - C * A' * B
  let L : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 0 (C * A') 1
  let U : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 (A' * B) 0 1
  let L' : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 0 (-(C * A')) 1
  let U' : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 (-(A' * B)) 0 1
  let K := fromBlocks A 0 0 S
  let K' := fromBlocks A' 0 0 S'
  have hC : C * A' * A = C := by
    rw [Matrix.mul_assoc, hA', Matrix.mul_one]
  have hCS : C * A' * B + S = D := by
    rw [add_comm]
    exact sub_add_cancel D (C * A' * B)
  have hM : fromBlocks A B C D = L * K * U := by
    simp only [L, K, U, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, ← Matrix.mul_assoc,
      hA, hC, hCS]
  have hL : L * L' = 1 := by
    simp only [L, L', fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, zero_add, add_zero, add_neg_cancel, fromBlocks_one]
  have hL' : L' * L = 1 := by
    simp only [L, L', fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, zero_add, add_zero, neg_add_cancel, fromBlocks_one]
  have hU : U * U' = 1 := by
    simp only [U, U', fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, zero_add, add_zero, neg_add_cancel, fromBlocks_one]
  have hU' : U' * U = 1 := by
    simp only [U, U', fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.mul_one, zero_add, add_zero, add_neg_cancel, fromBlocks_one]
  have hK : K * K' = 1 := by
    simp only [K, K', S, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, hA, hS, fromBlocks_one]
  have hK' : K' * K = 1 := by
    simp only [K, K', S, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, hA', hS', fromBlocks_one]
  refine ⟨U' * K' * L', ?_, ?_, ?_⟩
  · exact (congrArg (· * (U' * K' * L')) hM).trans
      (cancel_factors hU hK hL)
  · exact (congrArg ((U' * K' * L') * ·) hM).trans
      (cancel_factors hL' hK' hU')
  · simp only [U', K', L', fromBlocks_multiply, toBlocks_fromBlocks₂₂,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]

end OMA.SchurAux

theorem OMA.solution : type_of% @OMA.S_mo_286455.main := by
  constructor
  · intro R _ m n _ _ _ _ A B C D _
    exact Matrix.det_fromBlocks₁₁ A B C D
  · intro R _ m n _ _ _ _ A A' B C D S'
    exact OMA.SchurAux.block_inverse A A' B C D S'
