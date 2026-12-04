import OMAStatements.S_oeis_a303255

open OMA.S_oeis_a303255

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303255.main) := by
  intro h
  obtain ⟨w, _, huniq⟩ := h 2 (by decide)
  have hshort : IsWondrousRepresentation 2 [2] := by
    simp [IsWondrousRepresentation, runFrom, step]
  have hlong : IsWondrousRepresentation 2 [2, 2, 1, 2] := by
    simp [IsWondrousRepresentation, runFrom, step]
  have heq : ([2] : List ℕ) = [2, 2, 1, 2] :=
    (huniq _ hshort).trans (huniq _ hlong).symm
  exact (by decide : ([2] : List ℕ) ≠ [2, 2, 1, 2]) heq
