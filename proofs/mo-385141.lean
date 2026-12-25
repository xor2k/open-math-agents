import OMAStatements.S_mo_385141
import Mathlib

open OMA.S_mo_385141

theorem OMA.solution : type_of% @OMA.S_mo_385141.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Unitary block direct sum and Kronecker tensor product
    intro n m U V hU hV
    have hbd : (Matrix.fromBlocks U 0 0 V).conjTranspose * Matrix.fromBlocks U 0 0 V = 1 := by
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp [hU, hV, Matrix.fromBlocks_one]
    have hdet : (Matrix.fromBlocks U 0 0 V).det = U.det * V.det :=
      Matrix.det_fromBlocks_zero₁₂ U 0 V
    have hkron : (Matrix.kroneckerMap (· * ·) U V).conjTranspose *
        Matrix.kroneckerMap (· * ·) U V = 1 := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq, star_mul']
      rw [Fintype.sum_prod_type]
      calc ∑ k1 : Fin n, ∑ k2 : Fin m, (star (U k1 i1) * star (V k2 i2)) * (U k1 j1 * V k2 j2)
          = ∑ k1 : Fin n, (star (U k1 i1) * U k1 j1) * ∑ k2 : Fin m, star (V k2 i2) * V k2 j2 :=
            Finset.sum_congr rfl fun k1 _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k2 _ => by ring
        _ = (∑ k1 : Fin n, star (U k1 i1) * U k1 j1) * (∑ k2 : Fin m, star (V k2 i2) * V k2 j2) :=
            (Finset.sum_mul _ _ _).symm
        _ = (U.conjTranspose * U) i1 j1 * (V.conjTranspose * V) i2 j2 := by
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ = (1 : Matrix (Fin n) (Fin n) ℂ) i1 j1 * (1 : Matrix (Fin m) (Fin m) ℂ) i2 j2 := by
            rw [hU, hV]
        _ = if i1 = j1 ∧ i2 = j2 then 1 else 0 := by
            by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2, Matrix.one_apply]
    exact ⟨hbd, hdet, hkron⟩
  · -- (2) Pauli Clifford algebra Cl_2 ~= M_2(C) relations
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli2, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, pauli2]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.det_fin_two]; simp [pauli1]
    · rw [Matrix.det_fin_two]; simp [pauli2, Complex.I_mul_I]
    · rw [Matrix.det_fin_two]; simp [pauli3]
  · -- (3) Koszul sign multiplicativity
    intro a1 a2 b1 b2
    have he : (a1 + b1) * (a2 + b2) = a1 * a2 + a1 * b2 + b1 * a2 + b1 * b2 := by ring
    rw [he, pow_add, pow_add, pow_add]
  · -- (4) Z/2-graded ring table for KU^0 x KU^1
    intro x1 y1 x2 y2; dsimp only
    exact ⟨by ext <;> ring, by ext <;> ring, by ext <;> norm_num⟩
