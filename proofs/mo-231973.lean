import OMAStatements.S_mo_231973
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hQ hdet
  have key : Q.transpose * fromCols B (Q.submatrix id Sum.inr) =
      fromBlocks (Q.transpose.submatrix Sum.inl id * B) 0
        (Q.transpose.submatrix Sum.inr id * B) 1 := by
    ext (i | i) (j | j)
    · simp [fromCols, mul_apply]
    · have := congrFun (congrFun hQ (Sum.inl i)) (Sum.inr j)
      simp only [mul_apply, transpose_apply, one_apply] at this
      simp [fromCols, mul_apply, this]
    · simp [fromCols, mul_apply]
    · have := congrFun (congrFun hQ (Sum.inr i)) (Sum.inr j)
      simp only [mul_apply, transpose_apply] at this
      simp [fromCols, mul_apply, this, one_apply]
  have h := congrArg det key
  rw [det_mul, det_transpose, hdet, one_mul, det_fromBlocks_zero₁₂] at h
  simpa using h.symm
