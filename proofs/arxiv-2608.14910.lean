import OMAStatements.S_arxiv_2608_14910

open OMA.S_arxiv_2608_14910

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14910.main := by
  intro la mu hle
  have corners : ∀ b ∈ (nuPlus la mu).cells \ (nuMinus la mu).cells,
      (b.1 + 1, b.2) ∉ nuPlus la mu ∧ (b.1, b.2 + 1) ∉ nuPlus la mu := by
    intro b hb
    obtain ⟨hbPlus, hbMinus⟩ := Finset.mem_sdiff.mp hb
    change b ∈ la.cells ∩ mu.cells at hbPlus
    obtain ⟨hbLa, hbMu⟩ := Finset.mem_inter.mp hbPlus
    change b ∉ (ctrim1 la).cells ∪ (rtrim1 mu).cells at hbMinus
    constructor
    · intro h
      change (b.1 + 1, b.2) ∈ la.cells ∩ mu.cells at h
      apply hbMinus
      apply Finset.mem_union_left
      change b ∈ la.cells.filter _
      exact Finset.mem_filter.mpr ⟨hbLa, (Finset.mem_inter.mp h).1⟩
    · intro h
      change (b.1, b.2 + 1) ∈ la.cells ∩ mu.cells at h
      apply hbMinus
      apply Finset.mem_union_right
      change b ∈ mu.cells.filter _
      exact Finset.mem_filter.mpr ⟨hbMu, (Finset.mem_inter.mp h).2⟩
  refine ⟨corners, ?_⟩
  let L := nuMinus la mu
  let U := nuPlus la mu
  let Subsets := {S : Finset (ℕ × ℕ) // S ⊆ U.cells \ L.cells}
  change L.cells ⊆ U.cells at hle
  let assemble (s : Subsets) : YoungDiagram :=
    { cells := L.cells ∪ s.val
      isLowerSet := by
        intro a b hba ha
        change a ∈ L.cells ∪ s.val at ha
        change b ∈ L.cells ∪ s.val
        rcases Finset.mem_union.mp ha with haL | haS
        · exact Finset.mem_union_left _ (L.isLowerSet hba haL)
        · by_cases hab : b = a
          · exact Finset.mem_union_right _ (hab.symm ▸ haS)
          · have haU := (Finset.mem_sdiff.mp (s.property haS)).1
            have hbU : b ∈ U.cells := U.isLowerSet hba haU
            apply Finset.mem_union_left
            by_contra hbL
            have hc := corners b (Finset.mem_sdiff.mpr ⟨hbU, hbL⟩)
            by_cases hrow : b.1 < a.1
            · exact hc.1 (U.isLowerSet (Prod.mk_le_mk.mpr ⟨hrow, hba.2⟩) haU)
            · have heq : b.1 = a.1 := le_antisymm hba.1 (Nat.le_of_not_gt hrow)
              have hcol : b.2 < a.2 := by
                apply lt_of_le_of_ne hba.2
                intro heq'
                exact hab (Prod.ext heq heq')
              exact hc.2 (U.isLowerSet (Prod.mk_le_mk.mpr ⟨hba.1, hcol⟩) haU) }
  refine ⟨{
    toFun := fun d => ⟨d.val.cells \ L.cells, ?_⟩
    invFun := fun s => ⟨assemble s, ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }⟩
  · intro b hb
    obtain ⟨hbd, hbL⟩ := Finset.mem_sdiff.mp hb
    exact Finset.mem_sdiff.mpr ⟨d.property.2 hbd, hbL⟩
  · change L.cells ⊆ L.cells ∪ s.val
    exact Finset.subset_union_left
  · change L.cells ∪ s.val ⊆ U.cells
    intro b hb
    rcases Finset.mem_union.mp hb with hbL | hbS
    · exact hle hbL
    · exact (Finset.mem_sdiff.mp (s.property hbS)).1
  · intro d
    apply Subtype.ext
    apply YoungDiagram.ext
    change L.cells ∪ (d.val.cells \ L.cells) = d.val.cells
    ext b
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hbL | ⟨hbd, _⟩)
      · exact d.property.1 hbL
      · exact hbd
    · intro hbd
      by_cases hbL : b ∈ L.cells
      · exact Or.inl hbL
      · exact Or.inr ⟨hbd, hbL⟩
  · intro s
    apply Subtype.ext
    change (L.cells ∪ s.val) \ L.cells = s.val
    ext b
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hbL | hbS, hnL⟩
      · exact (hnL hbL).elim
      · exact hbS
    · intro hbS
      exact ⟨Or.inr hbS, (Finset.mem_sdiff.mp (s.property hbS)).2⟩
  · intro d e
    change d.val.cells \ L.cells ⊆ e.val.cells \ L.cells ↔ d.val.cells ⊆ e.val.cells
    constructor
    · intro h b hbd
      by_cases hbL : b ∈ L.cells
      · exact e.property.1 hbL
      · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hbd, hbL⟩))).1
    · intro h b hb
      obtain ⟨hbd, hbL⟩ := Finset.mem_sdiff.mp hb
      exact Finset.mem_sdiff.mpr ⟨h hbd, hbL⟩
