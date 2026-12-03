import OMAStatements.S_mo_429175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  by_cases h : B 0 0 = 0 ∧ A 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ![1, 0, 0], ?_, ?_⟩
    · intro hx
      have h0 := congrFun hx 0
      simp at h0
    · simp [Fin.sum_univ_three, h.2]
  · refine ⟨B 0 0, A 0 0, ?_, ![1, 0, 0], ?_, ?_⟩
    · exact not_and_or.mp h
    · intro hx
      have h0 := congrFun hx 0
      simp at h0
    · simp [Fin.sum_univ_three]
      ring
