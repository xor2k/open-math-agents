import OMAStatements.S_mo_358964
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358964.main := by
  intro xf yf a ha hf x y
  unfold OMA.S_mo_358964.P
  set d1 := Real.sqrt (x ^ 2 + y ^ 2) with hd1
  set d2 := Real.sqrt ((x - xf) ^ 2 + (y - yf) ^ 2) with hd2
  have h1 : d1 ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : d2 ^ 2 = (x - xf) ^ 2 + (y - yf) ^ 2 := Real.sq_sqrt (by positivity)
  have p1 : 0 ≤ d1 := Real.sqrt_nonneg _
  have p2 : 0 ≤ d2 := Real.sqrt_nonneg _
  have cs : (x * (x - xf) + y * (y - yf)) ^ 2 ≤ (d1 * d2) ^ 2 := by
    rw [mul_pow, h1, h2]; nlinarith [sq_nonneg (x * (y - yf) - y * (x - xf))]
  have cs' : x * (x - xf) + y * (y - yf) ≤ d1 * d2 :=
    (abs_le_of_sq_le_sq' cs (by positivity)).2
  have he : (d1 - d2) ^ 2 < 4 * a ^ 2 := by nlinarith
  have key : 16 * a ^ 2 * (x ^ 2 + y ^ 2 - a ^ 2) -
    (2 * xf * x + yf * (2 * y - yf) - xf ^ 2) * (8 * a ^ 2 + 2 * xf * x + 2 * yf * y - xf ^ 2 - yf ^ 2)
      = ((d1 + d2) ^ 2 - 4 * a ^ 2) * (4 * a ^ 2 - (d1 - d2) ^ 2) := by
    have : ((d1 + d2) ^ 2 - 4 * a ^ 2) * (4 * a ^ 2 - (d1 - d2) ^ 2)
        = 8 * a ^ 2 * (d1 ^ 2 + d2 ^ 2) - 16 * a ^ 4 - (d1 ^ 2 - d2 ^ 2) ^ 2 := by ring
    rw [this, h1, h2]; ring
  rw [key]
  have hpos : 0 < 4 * a ^ 2 - (d1 - d2) ^ 2 := by linarith
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · nlinarith
    · linarith
  · intro h
    rw [h]; ring
