import OMAStatements.S_mo_59807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨fun x _ => ⟨x 0 - x 1, ?_⟩, fun t => ⟨![t, 0, -t], ?_, ?_⟩, ?_⟩
  · funext i
    fin_cases i <;> simp
  · simp
  · funext i
    fin_cases i <;> simp
  · intro h
    have := congrFun h 0
    simp at this
