import OMAStatements.S_mo_145391

/-- Hall's theorem gives distinct representatives, and the candidate-set hypotheses
make their assignment a graph homomorphism over the base graph. -/
theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices hFiber hAdj
  have hall := Finset.all_card_le_biUnion_card_iff_existsInjective' choices
  constructor
  · intro hCard
    obtain ⟨pick, hInjective, hMem⟩ := hall.mp hCard
    let g : G →g H :=
      ⟨pick, fun {u v} huv => hAdj u v huv (pick u) (hMem u) (pick v) (hMem v)⟩
    exact ⟨g, hInjective, hMem, fun v => hFiber v (pick v) (hMem v)⟩
  · rintro ⟨g, hInjective, hMem, _⟩
    exact hall.mpr ⟨g, hInjective, hMem⟩
