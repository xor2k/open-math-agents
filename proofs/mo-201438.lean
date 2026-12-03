import OMAStatements.S_mo_201438

open OMA.S_mo_201438
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  have smul_mul_matrix (s : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
      (s • A) * B = s • (A * B) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  have mul_smul_matrix (s : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
      A * (s • B) = s • (A * B) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => mul_left_comm (A i k) s (B k j))
  have trace_sub_matrix (A B : Matrix (Fin n) (Fin n) ℝ) :
      Matrix.trace (A - B) = Matrix.trace A - Matrix.trace B := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Finset.sum_sub_distrib]
  have trace_smul_matrix (s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
      Matrix.trace (s • A) = s * Matrix.trace A := by
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  have trace_identity : Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, nsmul_eq_mul]
  simp only [sub_mul, mul_sub, hP, smul_mul_matrix, mul_smul_matrix,
    mul_one, one_mul, trace_sub_matrix, trace_smul_matrix, trace_identity]
  ring
