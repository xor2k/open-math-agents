import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  have hs : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 29 with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hu : 0 ≤ (5 + s) / 2 := by positivity
  have h12 : Real.sqrt ((5 + s) / 2) ^ (12 : ℤ) = ((5 + s) / 2) ^ 6 := by
    have := Real.sq_sqrt hu
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show 12 = 2 * 6 by norm_num, pow_mul, this]
  have huv : (5 + s) / 2 * ((s - 5) / 2) = 1 := by linear_combination (1/4) * hs
  have hinv : ((5 + s) / 2) ^ 6 * ((s - 5) / 2) ^ 6 = 1 := by
    rw [← mul_pow, huv]; norm_num
  have hm12 : Real.sqrt ((5 + s) / 2) ^ (-12 : ℤ) = ((s - 5) / 2) ^ 6 := by
    rw [zpow_neg, h12]
    exact inv_eq_of_mul_eq_one_right hinv
  rw [hm12, h12]
  have h6 : ((5 + s) / 2) ^ 6 + ((s - 5) / 2) ^ 6 = 19602 := by
    have e : ((5 + s) / 2) ^ 6 + ((s - 5) / 2) ^ 6 = (2 * (5 ^ 6 + 15 * 5 ^ 4 * s ^ 2 + 15 * 5 ^ 2 * s ^ 4 + s ^ 6)) / 64 := by ring
    rw [e]
    have h4 : s ^ 4 = 29 ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]
    have h6' : s ^ 6 = 29 ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs]
    rw [h4, h6', hs]; norm_num
  rw [h6]; norm_num
