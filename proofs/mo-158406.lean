import OMAStatements.S_mo_158406

theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  intro X Y _ _ hX hY e
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }, rfl⟩
  · apply continuous_iff_isClosed.mpr
    intro s hs
    rcases (hY s).mp hs with rfl | hf
    · exact isClosed_univ
    · exact (hX _).mpr (Or.inr (hf.preimage e.injective.injOn))
  · apply continuous_iff_isClosed.mpr
    intro s hs
    rcases (hX s).mp hs with rfl | hf
    · exact isClosed_univ
    · exact (hY _).mpr (Or.inr (hf.preimage e.symm.injective.injOn))
