import OMAStatements.S_mo_457634
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457634.main) := by
  intro h
  have hx : (![1, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) ∈ OMA.S_mo_457634.E8 := by
    refine ⟨Or.inl ?_, 0, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
      all_goals exact ⟨0, by simp⟩
    · simp [Fin.sum_univ_succ]
  have hn : ∑ i, (![1, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i ^ 2 ≤ 10 := by
    simp [Fin.sum_univ_succ]; norm_num
  have := h _ hx hn
  have hc : (Finset.univ.filter (fun i => (![1, -1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) i < 0)) = {1} := by
    ext i
    fin_cases i <;> simp
    all_goals norm_num
  rw [hc] at this
  simp at this
