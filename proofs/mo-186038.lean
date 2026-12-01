import OMAStatements.S_mo_186038

/-- Finiteness is invariant under changing a finite block of coordinates. -/
theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Finite, ?_, ?_⟩
  · intro block x y hxy hagree
    have hy : y ⊆ x ∪ (block : Set ℕ) := by
      intro n hn
      by_cases hnblock : n ∈ block
      · exact Or.inr hnblock
      · exact Or.inl ((hagree n hnblock).mpr hn)
    exact propext ⟨fun hx => (hx.union block.finite_toSet).subset hy,
      fun hyFinite => hyFinite.subset hxy⟩
  · intro h
    have heq := h ∅ Set.univ (Set.empty_subset _)
    exact Set.infinite_univ (heq.mp Set.finite_empty)
