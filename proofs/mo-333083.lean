import OMAStatements.S_mo_333083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333083.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d h
    have h1 : d < 4 := by nlinarith
    have h2 : -1 < d := by nlinarith
    interval_cases d <;> omega
  · intro d hd
    have e : (3 * ((d - 1) * (d - 2)) - 6) - (d * (d + 3) - 16) = 2 * (d - 2) * (d - 4) := by ring
    refine ⟨e, ?_⟩
    show 0 < (3 * ((d - 1) * (d - 2)) - 6) - (d * (d + 3) - 16)
    rw [e]
    have h1 : 0 < d - 2 := by omega
    have h2 : 0 < d - 4 := by omega
    positivity
  · intro χ A c k g χC hA hc h1 h2 h3
    refine ⟨by linarith, fun h => ?_⟩
    have key : 0 ≤ c + 4 * A + 4 * k := by
      by_contra hn
      have hn' : 0 < -(4 * k) - (c + 4 * A) := by linarith
      have hp : 0 < -(4 * k) + (c + 4 * A) := by linarith
      nlinarith [mul_pos hn' hp, sq_nonneg (c - 4 * A)]
    linarith
