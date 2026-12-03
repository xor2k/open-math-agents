import OMAStatements.S_arxiv_2309_15654

open OMA.S_arxiv_2309_15654

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_15654.main := by
  classical
  intro S C _ _ _ arity value oligomorphic n m atoms
  let cost := fun a : Fin n → C => ∑ i, atomicCost value a (atoms i)
  have invariant (a b : Fin n → C) (h : (tupleOrbits value n).r a b) :
      cost a = cost b := by
    obtain ⟨e, he, rfl⟩ := h
    apply Finset.sum_congr rfl
    intro i _
    cases atoms i with
    | relation r vars =>
      exact (he r (a ∘ vars)).symm
    | equal j k =>
      simp [atomicCost, e.injective.eq_iff]
    | empty j =>
      rfl
  let orbitCost : Quotient (tupleOrbits value n) → WithTop ℚ :=
    Quotient.lift cost invariant
  have hrange : Set.range orbitCost = Set.range cost := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
  let _ : Finite (Quotient (tupleOrbits value n)) := oligomorphic n
  have hfinite : (Set.range cost).Finite := hrange ▸ Set.finite_range orbitCost
  let a₀ : Fin n → C := fun _ => Classical.choice ‹Nonempty C›
  let costs := hfinite.toFinset
  have hnonempty : costs.Nonempty := by
    refine ⟨cost a₀, ?_⟩
    simp [costs]
  have hmem : costs.min' hnonempty ∈ Set.range cost := by
    simpa [costs] using costs.min'_mem hnonempty
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ⟨⟨a, rfl⟩, ?_⟩⟩
  intro x hx
  change cost a ≤ x
  rw [ha]
  exact costs.min'_le x (by simpa [costs] using hx)
