import OMAStatements.S_mo_98197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hS hd
  have hH : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS
  have hdet := hH.det_eq_prod_eigenvalues
  have htr := hH.trace_eq_sum_eigenvalues
  have h2 : (S * S).trace = ∑ i, hH.eigenvalues i ^ 2 := by
    have hs := hH.spectral_theorem
    set D := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin 3 → ℝ) with hD
    have hS2 := congrArg (fun T => T * T) hs
    simp only [← map_mul] at hS2
    rw [Unitary.conjStarAlgAut_apply] at hS2
    have hUU : star (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) * (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
      simp
    rw [hS2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    simp [hD, Matrix.trace, Matrix.diagonal_mul_diagonal, sq]
  have e : OMA.S_mo_98197.q0 S = 2 * (S * S).trace - S.trace ^ 2 := by
    simp [OMA.S_mo_98197.q0, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.IsSymm.apply hS]
    ring
  rw [hd] at hdet
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hdet.symm
  rw [e, h2]
  simp only [RCLike.ofReal_real_eq_id, id] at htr
  rw [htr]
  fin_cases i <;> simp at hi <;> simp [Fin.sum_univ_three, hi] <;> nlinarith [sq_nonneg (hH.eigenvalues 0 - hH.eigenvalues 1), sq_nonneg (hH.eigenvalues 0 - hH.eigenvalues 2), sq_nonneg (hH.eigenvalues 2 - hH.eigenvalues 1)]
