import OMAStatements.S_mo_362799

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨?_, ?_, ?_⟩
  · let generators : P → (P → ℕ) := fun p => Pi.single p 1
    refine ⟨generators, top_unique ?_⟩
    intro f _
    have hf : (∑ p : P, f p • generators p) = f := by
      funext q
      rw [Finset.sum_apply, Fintype.sum_eq_single q]
      · simp [generators]
      · intro p hp
        simp [generators, Pi.single_eq_of_ne hp.symm]
    rw [← hf]
    apply AddSubmonoid.sum_mem
    intro p _
    have hp : generators p ∈ AddSubmonoid.closure (Set.range generators) :=
      AddSubmonoid.subset_closure (Set.mem_range_self p)
    exact AddSubmonoid.nsmul_mem _ hp (f p)
  · intro a b
    constructor
    · intro hab
      refine ⟨fun p => b p - a p, ?_⟩
      funext p
      exact (Nat.add_sub_of_le (hab p)).symm
    · rintro ⟨c, rfl⟩ p
      exact Nat.le_add_right (a p) (c p)
  · let downset : P → (P → ℕ) := fun p q => if q ≤ p then 1 else 0
    refine ⟨OrderEmbedding.ofMapLEIff downset ?_⟩
    intro a b
    constructor
    · intro hab
      by_contra hn
      simpa [downset, hn] using hab a
    · intro hab q
      by_cases hqa : q ≤ a
      · simp [downset, hqa, hqa.trans hab]
      · simp [downset, hqa]
