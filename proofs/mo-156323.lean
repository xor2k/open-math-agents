import OMAStatements.S_mo_156323
import Mathlib

open OMA.S_mo_156323 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  let z : ℂ := (1 - x)⁻¹
  let S : Matrix (Fin r) (Fin r) ℂ := ∑ j ∈ Finset.range r, (z • A) ^ j
  let K : Matrix (Fin r) (Fin r) ℂ := (x - 1) • (1 : Matrix (Fin r) (Fin r) ℂ) + A
  have scalar_eq (m : Type) [Fintype m] [DecidableEq m] (t : ℂ) :
      scalar m t = t • (1 : Matrix m m ℂ) :=
    (smul_one_eq_diagonal t).symm
  -- The lower-right block is the characteristic matrix of the nilpotent matrix `-A`.
  have hnil : IsNilpotent (-A) := (show IsNilpotent A from ⟨r, hA⟩).neg
  have hpoly : (-A).charpoly = Polynomial.X ^ r := by
    simpa using sub_eq_zero.mp (isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have hdet : K.det = (x - 1) ^ r := by
    simpa only [K, scalar_eq, sub_neg_eq_add, hpoly, Polynomial.eval_pow, Polynomial.eval_X]
      using (eval_charpoly (-A) (x - 1)).symm
  have hz : (x - 1) * z = -1 := by
    dsimp [z]
    rw [← neg_sub (1 : ℂ) x, neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hx.symm)]
  have hfactor : K = (x - 1) • (1 - z • A) := by
    simp only [K, smul_sub, smul_smul, hz, neg_one_smul, sub_neg_eq_add]
  -- The finite geometric sum gives the inverse of the lower-right block.
  have hgeom : S * (1 - z • A) = 1 := by
    simpa only [S, smul_pow, hA, smul_zero, sub_zero] using geom_sum_mul_neg (z • A) r
  have hinv : -(z • S) * K = 1 := by
    rw [← neg_smul, hfactor, smul_mul_assoc, mul_smul_comm, smul_smul, hgeom,
      neg_mul, mul_comm z (x - 1), hz, neg_neg, one_smul]
  have hscalar : scalar (Fin n ⊕ Fin r) x =
      fromBlocks (scalar (Fin n) x) 0 0 (scalar (Fin r) x) := by
    simp only [scalar_eq, ← fromBlocks_one (l := Fin n) (m := Fin r), fromBlocks_smul, smul_zero]
  have hK : scalar (Fin r) x + -(1 - A) = K := by
    dsimp only [K]
    rw [scalar_eq, sub_smul, one_smul]
    abel
  have hblock : scalar (Fin n ⊕ Fin r) x - splitMatrix D B C A =
      fromBlocks (scalar (Fin n) x - D) (-B) C K := by
    rw [hscalar, splitMatrix, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [zero_add, neg_neg, hK, ← sub_eq_add_neg, zero_sub]
  let : Invertible K := invertibleOfLeftInverse K (-(z • S)) hinv
  rw [eval_charpoly, eval_charpoly, hblock, det_fromBlocks₂₂, hdet, invOf_eq_left_inv hinv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, pathMatrix, sub_add_eq_sub_sub]
  rfl
