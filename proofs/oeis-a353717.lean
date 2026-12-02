import OMAStatements.S_oeis_a353717

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  classical
  intro a _ ha
  have hindex : ∀ n, S_oeis_a353717.index a (a n) = (n : ℤ) := by
    intro n
    have h : ∃ k, a k = a n := ⟨n, rfl⟩
    have hn : Nat.find h = n := ha.1 (Nat.find_spec h)
    simp [S_oeis_a353717.index, h, hn]
  refine ⟨hindex, ?_⟩
  intro m
  obtain ⟨n, rfl⟩ := ha.2 m
  rw [hindex n, Int.toNat_natCast]
