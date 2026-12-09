import OMAStatements.S_mo_284251
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  set T := OMA.S_mo_284251.A.submatrix Fin.succ Fin.castSucc with hT
  let L : Matrix (Fin 4) (Fin 5) ℚ := !![1,0,0,0,0;0,1,0,0,0;0,0,1,0,0;0,0,0,1,0]
  let R : Matrix (Fin 5) (Fin 4) ℚ := !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1;0,0,0,0]
  let B : Matrix (Fin 5) (Fin 4) ℚ := !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1;0,0,-1,1]
  have h1 : T = B * (L * T) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      simp [hT, B, L, OMA.S_mo_284251.A]
  have h2 : L * T * R = !![1,1,0,0;1,2,1,0;0,1,0,1;0,1,1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      simp [hT, R, L, OMA.S_mo_284251.A]
  apply le_antisymm
  · calc T.rank = (B * (L * T)).rank := by rw [← h1]
      _ ≤ (L * T).rank := Matrix.rank_mul_le_right _ _
      _ ≤ 4 := by simpa using Matrix.rank_le_height (L * T)
  · have hu : IsUnit (!![1,1,0,0;1,2,1,0;0,1,0,1;0,1,1,1] : Matrix (Fin 4) (Fin 4) ℚ) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      norm_num
    have h3 := Matrix.rank_of_isUnit _ hu
    rw [← h2] at h3
    have h4 : (L * T * R).rank ≤ T.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    simpa [h3] using h4
