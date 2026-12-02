import OMAStatements.S_mo_412548

theorem OMA.solution : type_of% @OMA.S_mo_412548.main := by
  intro s
  constructor
  · intro hs
    exact ⟨hs.isClosed, hs.totallyBounded.isBounded⟩
  · rintro ⟨hclosed, hbounded⟩
    obtain ⟨a, ha⟩ := hbounded.bddBelow
    obtain ⟨b, hb⟩ := hbounded.bddAbove
    have hsubset : s ⊆ Set.Icc a b := fun _ hx => ⟨ha hx, hb hx⟩
    -- adapted from `isCompact_closure_H10` in proofs/mo-395569.lean
    exact isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(totallyBounded_Icc a b).subset hsubset, hclosed.isComplete⟩
