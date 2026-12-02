import OMAStatements.S_mo_496974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA h
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp hA).2
  rw [Matrix.det_fin_two] at hdet
  have e := fun i j => congrFun (congrFun h i) j
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  by_cases ht : A 0 0 + A 1 1 = 0
  · exfalso
    have hd : A 1 1 = - A 0 0 := by linear_combination ht
    rw [hd] at e11 hdet
    have h2 : (0:ℂ) = 2 := by linear_combination e00 + hdet
    norm_num at h2
  · have hb : A 0 1 = 0 := by
      have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
      simpa [ht] using this
    have hc : A 1 0 = 0 := by
      have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
      simpa [ht] using this
    rw [hb, hc] at hdet e00 e11
    have ha : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination e00
    have hd : A 1 1 = A 0 0 := by
      have h0 : A 0 0 ≠ 0 := by intro h0; rw [h0] at e00; norm_num at e00
      have : A 0 0 * (A 1 1 - A 0 0) = 0 := by linear_combination hdet - e00
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 h0
      · linear_combination h1
    rcases mul_eq_zero.mp ha with h1 | h1
    · left
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd] <;> linear_combination h1
    · right
      ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd] <;> linear_combination h1
