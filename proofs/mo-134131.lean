import OMAStatements.S_mo_134131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have h1 : 1 + x ≠ 0 := fun h0 => hx (by linarith)
  refine ⟨y / (1 + x), ?_, ?_⟩
  · have h2 : (1 + x) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith
  · have h2 : (1 + x) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination y * h
