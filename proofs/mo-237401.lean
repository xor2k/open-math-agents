import OMAStatements.S_mo_237401

theorem OMA.solution : type_of% @OMA.S_mo_237401.main := by
  refine ⟨by decide, ?_⟩
  intro E hE hU
  subst hU
  have h := hE (0, 0) (Finset.mem_univ _) (0, 1) (Finset.mem_univ _) (by decide)
  exact h.1 rfl
