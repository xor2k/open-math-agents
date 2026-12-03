import OMAStatements.S_mo_432995
import Mathlib

open OMA.S_mo_432995

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  constructor
  · intro x y heven hnonzero
    obtain ⟨k, hk⟩ := heven
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
      omega
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]
      omega
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      omega
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      omega
  · decide
