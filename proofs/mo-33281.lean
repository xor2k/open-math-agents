import OMAStatements.S_mo_33281
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_33281.main := by
  intro x y
  constructor
  · intro h
    have hx : x = 0 := by
      by_contra hne
      have h1 : 0 < x ^ 2 := by positivity
      have h2 : |y| ^ 2 = (x ^ 2) ^ 2 + 1 := by rw [sq_abs, h]; ring
      have h3 : 0 ≤ |y| := abs_nonneg y
      have h4 : x ^ 2 < |y| := by nlinarith
      have h5 : x ^ 2 + 1 ≤ |y| := h4
      nlinarith
    subst hx
    refine ⟨rfl, ?_⟩
    have h6 : y ^ 2 = 1 := by simpa using h
    have h7 : (y - 1) * (y + 1) = 0 := by linarith [h6, sq y, mul_comm y 1, (by ring : (y - 1) * (y + 1) = y ^ 2 - 1)]
    rcases mul_eq_zero.mp h7 with h8 | h8
    · left; omega
    · right; omega
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
