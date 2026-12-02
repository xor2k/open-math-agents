import OMAStatements.S_mo_447455
import Mathlib

namespace Helper447455
open OMA.S_mo_447455

theorem alpha_eq (m : ℚ) (h : 0 ≤ m) : alpha m = m ^ 2 - m + 1 := by
  unfold alpha
  have : m + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem mainAux : ∀ n : ℕ,
    ((n : ℚ) + 1) ^ 5 * alpha ((n : ℚ) + 2) =
        (2 * n + 1) * ((n : ℚ) ^ 4 + 2 * n ^ 3 + 10 * n ^ 2 + 9 * n + 3) * alpha ((n : ℚ) + 1)
          - (n : ℚ) ^ 5 * alpha (n : ℚ) ∧
    ((n : ℚ) + 1) ^ 5 * beta ((n : ℚ) + 2) =
        (2 * n + 1) * ((n : ℚ) ^ 4 + 2 * n ^ 3 + 10 * n ^ 2 + 9 * n + 7) * beta ((n : ℚ) + 1)
          - (n : ℚ) ^ 5 * beta (n : ℚ) ∧
    ((n : ℚ) + 1) ^ 5 * gamma ((n : ℚ) + 2) =
        (2 * n + 1) * ((n : ℚ) ^ 4 + 2 * n ^ 3 + 20 * n ^ 2 + 19 * n + 13) * gamma ((n : ℚ) + 1)
          - (n : ℚ) ^ 5 * gamma (n : ℚ) := by
  intro n
  have h0 : (0:ℚ) ≤ n := Nat.cast_nonneg n
  refine ⟨?_, ?_, ?_⟩
  · rw [alpha_eq _ (by positivity), alpha_eq _ (by positivity), alpha_eq _ h0]; ring
  · unfold beta; ring
  · unfold gamma; ring


end Helper447455

theorem OMA.solution : type_of% @OMA.S_mo_447455.main := Helper447455.mainAux
