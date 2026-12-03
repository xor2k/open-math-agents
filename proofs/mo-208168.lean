import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨fun q t => if q = 0 then t else 0, fun q p x => if q = 0 then h p x else 0, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte]
      exact LipschitzWith.id
    · simp only [hq, ↓reduceIte]
      exact (LipschitzWith.const 0).weaken (by simp)
  · intro q p
    by_cases hq : q = 0
    · simp only [hq, ↓reduceIte]
      exact hh p
    · simp only [hq, ↓reduceIte]
      exact (LipschitzWith.const 0).weaken (by simp)
  · intro x
    rw [Finset.sum_eq_single (0 : Fin (2 * n + 1))]
    · simp
    · intro q _ hq
      simp [hq]
    · intro hmem
      exact (hmem (Finset.mem_univ 0)).elim
