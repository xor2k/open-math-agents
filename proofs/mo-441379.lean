import OMAStatements.S_mo_441379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, b, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  have h1 := h (0, 0) (by simp)
  have h2 := h (1, 0) (by simp)
  have h3 := h (0, 1) (by simp)
  have h4 := h (1, 1) (by simp)
  refine ⟨b.1, b.2, a, ha, ?_, ?_, ?_⟩
  · have e1 : a • ((0 : ℕ), (0 : ℕ)) + b = (b.1, b.2) := by ext <;> simp
    have e2 : a • ((1 : ℕ), (0 : ℕ)) + b = (b.1 + a, b.2) := by ext <;> simp [add_comm]
    rw [← e1, ← e2, h1, h2]
  · have e1 : a • ((0 : ℕ), (0 : ℕ)) + b = (b.1, b.2) := by ext <;> simp
    have e2 : a • ((0 : ℕ), (1 : ℕ)) + b = (b.1, b.2 + a) := by ext <;> simp [add_comm]
    rw [← e1, ← e2, h1, h3]
  · have e1 : a • ((0 : ℕ), (0 : ℕ)) + b = (b.1, b.2) := by ext <;> simp
    have e2 : a • ((1 : ℕ), (1 : ℕ)) + b = (b.1 + a, b.2 + a) := by ext <;> simp [add_comm]
    rw [← e1, ← e2, h1, h4]
