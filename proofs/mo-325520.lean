import OMAStatements.S_mo_325520
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_325520
open scoped BigOperators Kronecker ComplexOrder

namespace OMA.Mo325520

private def swapSecond (α β : Type*) : (α × β) × (α × β) ≃ (α × β) × (α × β) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private lemma partialTranspose_mul_kronecker {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) K)
    (P R : Matrix (Fin m) (Fin m) K) (Q S : Matrix (Fin n) (Fin n) K) :
    partialTranspose ((P ⊗ₖ Q) * A * (R ⊗ₖ S)) =
      (P ⊗ₖ Sᵀ) * partialTranspose A * (R ⊗ₖ Qᵀ) := by
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  simp only [partialTranspose, Matrix.mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swapSecond (Fin m) (Fin n)) _ _ ?_
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
  dsimp [swapSecond]
  ring

private lemma det_partialTranspose_mul {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) K)
    (P R : Matrix (Fin m) (Fin m) K) (Q S : Matrix (Fin n) (Fin n) K)
    (hPR : P * R = 1) (hQS : Q * S = 1) :
    (partialTranspose ((P ⊗ₖ Q) * A * (R ⊗ₖ S))).det = (partialTranspose A).det := by
  have hQS' : Sᵀ * Qᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hQS
  have h : (P ⊗ₖ Sᵀ) * (R ⊗ₖ Qᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hPR, hQS', Matrix.one_kronecker_one]
  rw [partialTranspose_mul_kronecker, Matrix.det_mul_right_comm, h, Matrix.one_mul]

private def blockIndex : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun p := if p.1 = p.2 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i => (i, i)) (fun i => (i, 1 - i))
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  right_inv := by
    rintro (i | i) <;> fin_cases i <;> decide

private def symBlock (a b t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (t : ℂ); (t : ℂ), (b : ℂ)]

-- The two blocks are indexed by the even and odd parity basis vectors, respectively.
private noncomputable def xState (w z : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.reindex blockIndex.symm blockIndex.symm
    (Matrix.fromBlocks (symBlock (1/4) (1/4) w) 0 0 (symBlock (2/5) (1/10) z))

private lemma partialTranspose_xState (w z : ℝ) :
    partialTranspose (xState w z) = xState z w := by
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

private lemma trace_xState (w z : ℝ) : (xState w z).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.diag_apply]
  change (((↑(1/4 : ℝ) + ↑(2/5 : ℝ)) + (↑(1/10 : ℝ) + ↑(1/4 : ℝ))) : ℂ) = 1
  norm_num

private lemma leftMarginal_xState (w z w' z' : ℝ) :
    leftMarginal (xState w z) = leftMarginal (xState w' z') := by
  ext i k : 1
  simp only [leftMarginal, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> rfl

private lemma rightMarginal_xState (w z w' z' : ℝ) :
    rightMarginal (xState w z) = rightMarginal (xState w' z') := by
  ext j l : 1
  simp only [rightMarginal, Fin.sum_univ_two]
  fin_cases j <;> fin_cases l <;> rfl

private lemma det_symBlock (a b t : ℝ) : (symBlock a b t).det = (↑(a * b - t ^ 2) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [symBlock, pow_two]

private lemma det_xState (w z : ℝ) :
    (xState w z).det = (↑(((1/4) * (1/4) - w ^ 2) * ((2/5) * (1/10) - z ^ 2) : ℝ) : ℂ) := by
  rw [xState, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, det_symBlock, det_symBlock,
    Complex.ofReal_mul]

private lemma charpoly_symBlock (a b t : ℝ) :
    (symBlock a b t).charpoly = Polynomial.X ^ 2 - Polynomial.C (↑(a + b) : ℂ) * Polynomial.X +
      Polynomial.C (↑(a * b - t ^ 2) : ℂ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [symBlock, Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow]
  ring

private lemma charpoly_xState (w z : ℝ) :
    (xState w z).charpoly = (symBlock (1/4) (1/4) w).charpoly *
      (symBlock (2/5) (1/10) z).charpoly := by
  rw [xState, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]

private lemma posSemidef_symBlock {a b t : ℝ} (ha : 0 < a) (hd : t ^ 2 ≤ a * b) :
    (symBlock a b t).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; (↑(t / a) : ℂ), 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a : ℂ), (↑(b - t ^ 2 / a) : ℂ)]
  have hD : D.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact Complex.zero_le_real.mpr ha.le
    · exact Complex.zero_le_real.mpr
        (sub_nonneg.mpr ((div_le_iff₀ ha).mpr (by simpa only [mul_comm b a] using hd)))
  have hstar : star (↑(t / a) : ℂ) = ↑(t / a) := by simp
  have hcancel : (↑(t / a) : ℂ) * ↑a = ↑t := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ ha.ne']
  have hLD : L * D * Lᴴ = symBlock a b t := by
    ext i j : 1
    dsimp only [D]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · change 1 * (a : ℂ) * star 1 + 0 * ↑(b - t ^ 2 / a) * star 0 = ↑a
      simp
    · change 1 * (a : ℂ) * star (↑(t / a) : ℂ) + 0 * ↑(b - t ^ 2 / a) * star 1 = ↑t
      rw [hstar]
      simpa only [one_mul, zero_mul, add_zero] using
        (mul_comm (a : ℂ) (↑(t / a) : ℂ)).trans hcancel
    · change (↑(t / a) : ℂ) * ↑a * star 1 + 1 * ↑(b - t ^ 2 / a) * star 0 = ↑t
      simpa only [star_one, star_zero, mul_one, mul_zero, add_zero] using hcancel
    · change (↑(t / a) : ℂ) * ↑a * star (↑(t / a) : ℂ) +
          1 * ↑(b - t ^ 2 / a) * star 1 = ↑b
      rw [hstar, hcancel, star_one, one_mul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      ring
  rw [← hLD]
  exact hD.mul_mul_conjTranspose_same L

private lemma posSemidef_fromBlocks {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (Matrix.fromBlocks A 0 0 B)ᴴ = Matrix.fromBlocks A 0 0 B
    rw [Matrix.fromBlocks_conjTranspose, conjTranspose_zero, hA.isHermitian.eq, hB.isHermitian.eq]
  · intro x
    have h := add_nonneg (hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_def] using h

private lemma posSemidef_xState {w z : ℝ}
    (hw : w ^ 2 ≤ (1/4) * (1/4)) (hz : z ^ 2 ≤ (2/5) * (1/10)) :
    (xState w z).PosSemidef := by
  exact (posSemidef_fromBlocks (posSemidef_symBlock (by norm_num) hw)
    (posSemidef_symBlock (by norm_num) hz)).submatrix blockIndex

private lemma twoStates :
    ∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      A.charpoly = B.charpoly ∧ leftMarginal A = leftMarginal B ∧
      rightMarginal A = rightMarginal B ∧
      (partialTranspose A).det = -(9 / 6400 : ℂ) ∧
      (partialTranspose B).det = (63 / 160000 : ℂ) ∧
      ¬ (partialTranspose A).PosSemidef ∧ (partialTranspose B).PosSemidef := by
  let A := xState (1/4) 0
  let B := xState (3/20) (1/5)
  have hdetA : (partialTranspose A).det = -(9 / 6400 : ℂ) := by
    dsimp only [A]
    rw [partialTranspose_xState, det_xState]
    norm_num
  have hdetB : (partialTranspose B).det = (63 / 160000 : ℂ) := by
    dsimp only [B]
    rw [partialTranspose_xState, det_xState]
    norm_num
  refine ⟨A, B, posSemidef_xState (by norm_num) (by norm_num),
    posSemidef_xState (by norm_num) (by norm_num), trace_xState _ _, trace_xState _ _,
    ?_, leftMarginal_xState _ _ _ _, rightMarginal_xState _ _ _ _, hdetA, hdetB, ?_, ?_⟩
  · dsimp only [A, B]
    simp only [charpoly_xState, charpoly_symBlock]
    norm_num
    ring
  · intro h
    have hd := h.det_nonneg
    rw [hdetA] at hd
    have hre := (Complex.le_def.mp hd).1
    norm_num at hre
  · dsimp only [B]
    rw [partialTranspose_xState]
    exact posSemidef_xState (by norm_num) (by norm_num)

end OMA.Mo325520

open OMA.Mo325520 in
theorem OMA.solution : type_of% @OMA.S_mo_325520.main := by
  refine ⟨fun K _ m n => det_partialTranspose_mul, twoStates, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨A, B, hA, hB, htrA, htrB, hcp, hl, hr, hdetA, hdetB, _, _⟩ := twoStates
  have he := hf A hA htrA
  rw [hcp, hl, hr, hf B hB htrB, hdetA, hdetB] at he
  have hre := congrArg Complex.re he
  norm_num at hre
