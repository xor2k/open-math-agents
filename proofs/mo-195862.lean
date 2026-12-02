import OMAStatements.S_mo_195862

open OMA.S_mo_195862

private def twoBoxRow : YoungDiagram :=
  YoungDiagram.ofRowLens [2] (by simp [List.sortedGE_iff_pairwise])

/-- For a row of length two and an empty second diagram, the two products at
`b = -2` evaluate to `1` and `-1`, respectively. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195862.main) := by
  intro h
  have hCells : twoBoxRow.cells = {(0, 0), (0, 1)} := by decide
  have hFirst : hook twoBoxRow ⊥ (0, 0) = 1 := by decide
  have hSecond : hook twoBoxRow ⊥ (0, 1) = 0 := by decide
  have hIndices : indices twoBoxRow (⊥ : YoungDiagram).transpose = {0, 1} := by decide
  have hCoeffZero : coefficient twoBoxRow (⊥ : YoungDiagram).transpose 0 = 1 := by decide
  have hCoeffOne : coefficient twoBoxRow (⊥ : YoungDiagram).transpose 1 = 1 := by decide
  have hRegular : Regular twoBoxRow ⊥ (-2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [hCells] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · norm_num [hFirst, linearFactor]
      · norm_num [hSecond, linearFactor]
    · simp
    · intro k hk _
      rw [hIndices] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> norm_num [linearFactor]
  have hZ : Z twoBoxRow ⊥ (-2) = 1 := by simp [Z]
  have hPredicted : predicted twoBoxRow ⊥ (-2) = -1 := by
    rw [predicted, hIndices]
    norm_num [Finset.prod_insert, hCoeffZero, hCoeffOne, linearFactor]
  have heq := h twoBoxRow ⊥ (-2) hRegular
  rw [hZ, hPredicted] at heq
  norm_num at heq
