import OMAStatements.S_mo_513707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hab : b = a := by
    have : b - a = 0 := by rw [← h₁]; module
    exact sub_eq_zero.1 this
  subst hab
  have hc : c = b := by
    have : c - b = 0 := by rw [← h₇]; module
    exact sub_eq_zero.1 this
  subst hc
  have hb : c = 0 := by
    have : c = (2:ℤ) • c - (3:ℤ) • c + (2:ℤ) • c := by module
    rw [this]; exact h₆
  subst hb
  refine ⟨rfl, rfl, rfl, ?_⟩
  simpa using h₂
