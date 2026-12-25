import OMAStatements.S_mo_383526

/- Two-open descent for compatible sections in a tower of sets. Levelwise unique gluing and naturality yield unique gluing on the inverse limit. This handles the equalizer step only, without identifying formal K-theory with a limit or treating higher descent. -/
theorem OMA.solution : type_of% @OMA.S_mo_383526.main := by
  intro A B C r s u v w hr hs b c hb hc h
  choose a ha using fun n => (h n).exists
  refine ⟨a, ?_, ?_⟩
  · intro n
    refine ⟨(h n).unique ?_ (ha n), ha n⟩
    rw [hr, hs, (ha (n+1)).1, (ha (n+1)).2, hb, hc]
    exact ⟨rfl, rfl⟩
  · intro x hx
    funext n
    exact (h n).unique (hx n).2 (ha n)
