import OMAStatements.S_mo_385665
import Mathlib

namespace Sol385665
open OMA.S_mo_385665
open Polynomial
lemma cp (M : Matrix (Fin 4) (Fin 4) ℝ) : M.charpoly = Matrix.det (Matrix.charmatrix M) := rfl

lemma EG0 : energy G0 = 6 := by
  have h1 : G0.charpoly = (X - 3) * (X + 1)^3 := by
    rw [cp, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    simp [G0, Matrix.charmatrix_apply, Matrix.diagonal, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    ring

  have h2 : (({3, -1, -1, -1} : Multiset ℝ).map (fun a => X - C a)).prod = (X - 3) * (X + 1)^3 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    linear_combination 
  unfold energy
  rw [h1, ← h2, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  norm_num

lemma EG2 : energy G2 = 4 := by
  have h1 : G2.charpoly = X^2 * (X - 2) * (X + 2) := by
    rw [cp, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    simp [G2, Matrix.charmatrix_apply, Matrix.diagonal, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    ring

  have h2 : (({0, 0, 2, -2} : Multiset ℝ).map (fun a => X - C a)).prod = X^2 * (X - 2) * (X + 2) := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    linear_combination 
  unfold energy
  rw [h1, ← h2, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  norm_num

lemma EG5 : energy G5 = 2 := by
  have h1 : G5.charpoly = X^2 * (X - 1) * (X + 1) := by
    rw [cp, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    simp [G5, Matrix.charmatrix_apply, Matrix.diagonal, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    ring

  have h2 : (({0, 0, 1, -1} : Multiset ℝ).map (fun a => X - C a)).prod = X^2 * (X - 1) * (X + 1) := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    linear_combination 
  unfold energy
  rw [h1, ← h2, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  norm_num

lemma EG4 : energy G4 = 2 * √2 := by
  have h1 : G4.charpoly = X^2 * (X^2 - 2) := by
    rw [cp, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    simp [G4, Matrix.charmatrix_apply, Matrix.diagonal, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    ring
  have e : C (√2) * C (√2) = 2 := by
    rw [← map_mul, Real.mul_self_sqrt (by norm_num), map_ofNat]
  have h2 : (({0, 0, √2, -√2} : Multiset ℝ).map (fun a => X - C a)).prod = X^2 * (X^2 - 2) := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    linear_combination X^2 * (-e)
  unfold energy
  rw [h1, ← h2, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  have : 0 ≤ √2 := Real.sqrt_nonneg _
  rw [abs_neg, abs_of_nonneg this]; simp; ring

lemma EG1 : energy G1 = 1 + √17 := by
  have h1 : G1.charpoly = X * (X + 1) * (X^2 - X - 4) := by
    rw [cp, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    simp [G1, Matrix.charmatrix_apply, Matrix.diagonal, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    ring
  have e1 : C ((1 + √17)/2) + C ((1 - √17)/2) = 1 := by
    rw [← map_add]; ring_nf; exact map_one C
  have e2 : C ((1 + √17)/2) * C ((1 - √17)/2) = -4 := by
    rw [← map_mul]
    have : (1 + √17)/2 * ((1 - √17)/2) = -4 := by
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 17 by norm_num); nlinarith
    rw [this, map_neg, map_ofNat]
  have h2 : (({0, -1, (1 + √17)/2, (1 - √17)/2} : Multiset ℝ).map (fun a => X - C a)).prod = X * (X + 1) * (X^2 - X - 4) := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    linear_combination X * (X + 1) * (-X * e1 + e2)
  unfold energy
  rw [h1, ← h2, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  have h17 : 1 < √17 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_of_pos (a := (1 + √17)/2) (by linarith), abs_of_neg (a := (1 - √17)/2) (by linarith)]; norm_num; ring

lemma EG3 : energy G3 = 2 * √5 := by
  have h1 : G3.charpoly = X^4 - 3 * X^2 + 1 := by
    rw [cp, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    simp [G3, Matrix.charmatrix_apply, Matrix.diagonal, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    ring
  have s5 := Real.mul_self_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have e1 : C ((1 + √5)/2) ^ 2 + C ((√5 - 1)/2) ^ 2 = 3 := by
    rw [← map_pow, ← map_pow, ← map_add]
    have : ((1 + √5)/2)^2 + ((√5 - 1)/2)^2 = 3 := by nlinarith
    rw [this, map_ofNat]
  have e2 : C ((1 + √5)/2) ^ 2 * C ((√5 - 1)/2) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_mul]
    have : ((1 + √5)/2)^2 * ((√5 - 1)/2)^2 = 1 := by
      have : ((1 + √5)/2) * ((√5 - 1)/2) = 1 := by nlinarith
      rw [← mul_pow, this]; simp
    rw [this, map_one]
  have h2 : (({(1 + √5)/2, -((1 + √5)/2), (√5 - 1)/2, -((√5 - 1)/2)} : Multiset ℝ).map (fun a => X - C a)).prod = X^4 - 3 * X^2 + 1 := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton]
    simp only [map_zero, map_one, map_neg, map_ofNat]
    linear_combination -X^2 * e1 + e2
  unfold energy
  rw [h1, ← h2, Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton]
  have h5 : 1 < √5 := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_neg, abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]; ring

end Sol385665

theorem OMA.solution : type_of% @OMA.S_mo_385665.main :=
  ⟨Sol385665.EG0, Sol385665.EG1, Sol385665.EG2, Sol385665.EG3, Sol385665.EG4, Sol385665.EG5⟩
