import OMAStatements.S_mo_187801

open OMA.S_mo_187801

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold points
    decide
  · unfold points
    decide
  · intro p hp
    simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h | h <;> subst p <;> norm_num [onCurve]
