import OMAStatements.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  constructor
  · intro V _ H e
    rfl
  · -- A single triple and its three pairs both give the complete graph.
    let H : Finset (Finset (Fin 3)) := {{0, 1, 2}}
    let K : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    refine ⟨H, K, ?_, ?_⟩
    · dsimp only [H, K]
      decide
    · ext a b
      change (a ≠ b ∧ ∃ e ∈ H, a ∈ e ∧ b ∈ e) ↔
        (a ≠ b ∧ ∃ e ∈ K, a ∈ e ∧ b ∈ e)
      dsimp only [H, K]
      fin_cases a <;> fin_cases b <;> decide
