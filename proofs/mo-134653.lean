import OMAStatements.S_mo_134653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134653.main := by
  intro R _ x u h0 h1 hr k hk
  have key : ∀ n : ℕ, (∀ m, u (m + n + 2) = u (m + 1) * u (n + 1) - u m * u n) ∧
      (∀ m, u (m + (n + 1) + 2) = u (m + 1) * u (n + 1 + 1) - u m * u (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun m => ?_, fun m => ?_⟩
      · have := hr m
        simp only [Nat.add_zero, h1, h0, mul_one]
        rw [this]; ring
      · have a := hr (m + 1)
        have b := hr m
        have c := hr 0
        simp only [zero_add, h1, h0, mul_one] at *
        rw [show m + 1 + 2 = m + 1 + 2 from rfl] at a
        rw [c]
        linear_combination a + x * b
    | succ n ih =>
      refine ⟨ih.2, fun m => ?_⟩
      have a := hr (m + (n + 1) + 1)
      have b := ih.2 m
      have c := ih.1 (m + 1)
      have d := ih.2 (m + 1)
      have e := hr (n + 1)
      have f := ih.1 m
      have g := ih.2 m
      have e1 : m + (n + 1 + 1) + 2 = m + (n + 1) + 1 + 2 := by ring
      have e2 : m + (n + 1) + 1 + 1 = m + (n + 1) + 2 := by ring
      have e3 : m + (n + 1) + 2 = m + n + 3 := by ring
      have e4 : m + (n + 1) + 1 = m + n + 2 := by ring
      have e5 : n + 1 + 1 + 1 = n + 3 := by ring
      have e6 : u (n + 1 + 1 + 1) = x * u (n + 1 + 1) - u (n + 1) := hr (n + 1)
      rw [e1, a, e2, e3, e4]
      rw [e3] at b
      have e7 : u (n + 1 + 1) = x * u (n + 1) - u n := hr n
      linear_combination x * b - f - u (m + 1) * e6 + u m * e7
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := (key j).1 j
  have e : 2 * (j + 1) = j + j + 2 := by ring
  rw [e, this]
  simp
  ring
