import OMAStatements.S_mo_159779

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  let K := fromBlocks A B B A
  let P := fromBlocks I 0 I I
  let Q := fromBlocks I 0 (-I) I
  have hPQ : P * Q = 1 := by
    simp [P, Q, I, fromBlocks_multiply, fromBlocks_one]
  have htriangular : Q * (K * P) = fromBlocks (A + B) B 0 (A - B) := by
    simp [Q, K, P, I, fromBlocks_multiply, sub_eq_add_neg, add_comm]
    abel
  have hfactor : K.charpoly = (A + B).charpoly * (A - B).charpoly := by
    simpa only [mul_assoc, hPQ, mul_one, htriangular, charpoly_fromBlocks_zero₂₁]
      using charpoly_mul_comm (K * P) Q
  refine ⟨hfactor, fun μ => ?_⟩
  change K.charpoly.IsRoot μ ↔ _
  simp only [hfactor, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]
