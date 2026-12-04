import OMAStatements.S_mo_472437

open OMA.S_mo_472437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  let p : Fin 1 → Fin 1 → ℝ := fun _ _ => 1 / 2
  have hp : IsPreference (inferInstance : PartialOrder (Fin 1)) p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      change (1 / 2 : ℝ) ∈ Set.Icc 0 1
      constructor <;> norm_num
    · intro i j
      dsimp [p]
      norm_num
    · intro i
      rfl
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  obtain ⟨c, hc, hbound⟩ := h 1 inferInstance p hp
  have hzero : loss p (fun _ => 0) = 0 := by
    simp [loss, p, Real.sigmoid_zero]
  have hle := hbound (fun _ => 0)
  rw [hzero] at hle
  exact (not_le_of_gt hc) hle
