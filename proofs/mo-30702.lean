import OMAStatements.S_mo_30702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := by
  intro a b c ha hb hc
  have key : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    have h1 : b + c ≠ 0 := by positivity
    have h2 : a + b ≠ 0 := by positivity
    rw [div_pow, div_pow, ← sub_eq_zero]
    have : b * c * (1 - a ^ 2 / (b + c) ^ 2) - a * b * (1 - c ^ 2 / (a + b) ^ 2)
        = b * (a + b + c) * ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)))
          / ((b + c) ^ 2 * (a + b) ^ 2) := by
      field_simp
      ring
    rw [this]
    constructor
    · intro h
      have hd : ((b + c) ^ 2 * (a + b) ^ 2) ≠ 0 := by positivity
      rcases div_eq_zero_iff.mp h with h | h
      · have hs : b * (a + b + c) ≠ 0 := by positivity
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hs
        · exact h
      · exact absurd h hd
    · intro h; rw [h]; simp
  refine ⟨key, fun h => ?_⟩
  have := key.mp h
  have hp : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by positivity
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith
