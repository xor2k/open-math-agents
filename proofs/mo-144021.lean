import OMAStatements.S_mo_144021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_144021.main := by
  refine ⟨?_, by decide⟩
  dsimp only
  have h1 : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two]; norm_num
  have h2 : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two]; norm_num
  have hΔ : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -1, 1] * !![1, 1; 0, 1] =
      !![0, 1; -1, 0] := by
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; fin_cases i <;> fin_cases j <;> norm_num
  have hbr : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -1, 1] * !![1, 1; 0, 1] =
      !![1, 0; -1, 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1] := by
    rw [hΔ]; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; fin_cases i <;> fin_cases j <;> norm_num
  have hΔ2 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 2 = -1 := by
    rw [pow_two]; ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.neg_apply, Matrix.one_apply, Fin.isValue]
    fin_cases i <;> fin_cases j <;> norm_num
  have hΔ4 : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hΔ2]; simp
  have hprod3 : ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -1, 1]) ^ 3 = -1 := by
    rw [pow_succ, pow_two]
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.neg_apply, Matrix.one_apply, Fin.isValue]
    fin_cases i <;> fin_cases j <;> norm_num
  have hprod6 : ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; -1, 1]) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, hprod3]; simp
  exact ⟨h1, h2, hbr, hΔ, by rw [hΔ]; exact hΔ2, by rw [hΔ]; exact hΔ4, hprod3, hprod6⟩
