import OMAStatements.S_oeis_a274332

open OMA.S_oeis_a274332

/-- Arrange the nine players in a `3 × 3` grid. In match `m`, player `m` rests,
and the other players in that row or column form one team. The four players
outside both the row and the column form the other team. -/
private def gridRole (m p : Fin 9) : Option Bool :=
  if m = p then none
  else some (decide (m.val / 3 = p.val / 3 ∨ m.val % 3 = p.val % 3))

/-- For a pair in the same row, the third cell in that row and the two cells
outside it in the unused column give the three matches as teammates. The same
count holds for a shared column. For a pair in different rows and columns, the
other two corners of their rectangle and the cell in the unused row and column
give those three matches. The two players rest in separate matches and are
opponents in four. -/
private theorem balancedFour : HasBalancedTournament 4 := by
  refine ⟨gridRole, ?_, ?_⟩ <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a274332.main) := by
  intro h
  exact (by decide : ¬ Nat.Prime (2 * 4 + 1)) ((h 4 (by decide)).mp balancedFour)
