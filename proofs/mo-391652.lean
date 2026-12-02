import OMAStatements.S_mo_391652

-- adapted from `OMA.solution` in proofs/arxiv-2212.12764.lean
theorem OMA.solution : type_of% @OMA.S_mo_391652.main := by
  intro X _ _ _ K f hf
  exact ⟨hf.fixedPoint f, hf.fixedPoint_isFixedPt, fun _ hx => hf.fixedPoint_unique hx⟩
