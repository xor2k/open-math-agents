import OMAStatements.S_mo_198168

theorem OMA.solution : type_of% @OMA.S_mo_198168.main := by
  intro R _ C A _ _ _ _ dC dA res cupC cupA dSquared resSurj resD resCup leibniz
    p q α β closedCup
  obtain ⟨x, hx⟩ := resSurj p α
  obtain ⟨y, hy⟩ := resSurj q β
  refine ⟨x, y, hx, hy, ?_⟩
  dsimp only
  rw [← leibniz p q x y]
  refine ⟨rfl, ?_, dSquared (p + q) (cupC p q x y), ?_⟩
  · simpa only [resD, resCup, hx, hy] using closedCup
  · intro x' y' hx' hy'
    refine ⟨cupC p q x y - cupC p q x' y', ?_, ?_⟩
    · simp only [map_sub, resCup, hx, hy, hx', hy', sub_self]
    · rw [← leibniz p q x' y', map_sub]
