import OMAStatements.S_mo_308289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308289.main := by
  have hcp : ∀ (K : Type) [Field K] (A : Matrix (Fin 2) (Fin 2) K),
      A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
    intro K _ A
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.diagonal_apply,
      map_add, map_sub, map_mul]
    ring
  refine ⟨fun K _ A B ↦ ⟨hcp K A, ?_⟩, ?_, ?_⟩
  · rw [hcp K A, hcp K B]
    constructor
    · intro h
      have hc0 := congrArg (Polynomial.coeff · 0) h
      have hc1 := congrArg (Polynomial.coeff · 1) h
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at hc0 hc1
      exact ⟨hc1, hc0⟩
    · rintro ⟨ht, hd⟩; rw [ht, hd]
  · intro K _ A P Q hPQ hQP
    constructor
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    · rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det, mul_assoc, ← Matrix.det_mul,
        hPQ, Matrix.det_one, mul_one]
  · intro K _ A
    simp [sq, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
