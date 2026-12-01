import OMAStatements.S_mo_63172

open CategoryTheory CategoryTheory.Limits

/-- Covariant representables preserve limits and jointly reflect them by testing at each
competing cone's vertex. -/
theorem OMA.solution : type_of% @OMA.S_mo_63172.main := by
  intro C _ J _ F c
  constructor
  · rintro ⟨hc⟩ X
    exact ⟨c.isLimitCoyonedaEquiv hc (Opposite.op X)⟩
  · intro h
    exact ⟨c.isLimitCoyonedaEquiv.symm (fun X => (h X.unop).some)⟩
