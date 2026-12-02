import OMAStatements.S_mo_392481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392481.main := by
  intro p hp h2
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  constructor
  · refine ⟨((p:ℤ)-1)/2, ?_, ?_, ?_⟩
    · omega
    · exact ⟨1, by omega⟩
    · symm; rw [abs_of_nonneg (by omega)]; exact max_eq_right (by omega)
  · rintro m ⟨x, hx, ⟨k, hk⟩, rfl⟩
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have : (1:ℤ) ≤ |k| := Int.one_le_abs hk0
    have h4 : (p:ℤ) ≤ |2*x+1| := by
      rw [hk, abs_mul]; nlinarith [abs_of_nonneg (show (0:ℤ) ≤ p by positivity)]
    have h5 : (p:ℤ) ≤ 2*|x|+1 := by
      calc (p:ℤ) ≤ |2*x+1| := h4
        _ ≤ |2*x|+|1| := abs_add_le _ _
        _ = 2*|x|+1 := by simp [abs_mul]
    have : ((p:ℤ)-1)/2 ≤ |x| := by omega
    exact le_trans this (le_max_right _ _)
