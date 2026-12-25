import OMAStatements.S_mo_179583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179583.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n A P Q t hPQ hQP
    have heq : 1 - t • (P * A * Q) = P * (1 - t • A) * Q := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPQ]
    rw [heq, Matrix.det_mul, Matrix.det_mul, mul_comm P.det, mul_assoc, ← Matrix.det_mul,
      hPQ, Matrix.det_one, mul_one]
  · intro K _ n m A B t
    have hblk : (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) K) - t • Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks (1 - t • A) 0 0 (1 - t • B) := by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  · intro K _ n A t ht
    rw [Matrix.eval_charpoly]
    have hmat : 1 - t • A = t • (t⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - A) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply] <;> field_simp [ht]
    have heval : Matrix.scalar (Fin n) t⁻¹ - A = t⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - A := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, heval]
  · intro K _ n r d t
    constructor
    · have hd : (1 : Matrix (Fin n) (Fin n) K) - t • Matrix.diagonal d =
          Matrix.diagonal (fun i ↦ 1 - t * d i) := by
        ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hd, Matrix.det_diagonal]
    · rw [Matrix.diagonal_pow, Matrix.trace_diagonal]; simp
