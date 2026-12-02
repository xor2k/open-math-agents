import OMAStatements.S_mo_472989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (hB.eigenvectorBasis i), ?_, ?_⟩
  · intro i
    have h := hB.mulVec_eigenvectorBasis i
    funext k
    rcases k with k | k
    · simp [A, Matrix.fromBlocks_mulVec]
    · have := congrFun h k
      simp [A, Matrix.fromBlocks_mulVec, this]
  · intro i j
    have h := hB.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at h
    have := h j i
    simp only [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp [dotProduct, Fintype.sum_sum_type] at this ⊢
    rw [this]
    simp [eq_comm]
