import OMAStatements.S_mo_180689

/-! With no constraints, the zero objective attains its minimum everywhere.
Every feasible point is the midpoint of two distinct feasible points. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180689.main) := by
  intro h
  have feasible_all (x : Fin 1 → ℝ) :
      x ∈ OMA.S_mo_180689.feasible (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 := by
    intro i
    exact Fin.elim0 i
  have minimum : ∃ x ∈ OMA.S_mo_180689.feasible (0 : Matrix (Fin 0) (Fin 1) ℝ) 0,
      ∀ y ∈ OMA.S_mo_180689.feasible (0 : Matrix (Fin 0) (Fin 1) ℝ) 0,
        dotProduct 0 x ≤ dotProduct 0 y := by
    refine ⟨0, feasible_all 0, ?_⟩
    intro y _
    simp only [zero_dotProduct, le_refl]
  obtain ⟨v, hv, _⟩ := h 0 1 0 0 0 minimum
  have endpoint : v + 1 = v :=
    (mem_extremePoints_iff_left.mp hv).2 (v + 1) (feasible_all (v + 1))
      (v - 1) (feasible_all (v - 1)) (mem_openSegment_add_sub v 1)
  have shifted : v + 1 = v + 0 := by simpa only [add_zero] using endpoint
  exact one_ne_zero (add_left_cancel shifted)
