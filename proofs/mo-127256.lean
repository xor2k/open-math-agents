import OMAStatements.S_mo_127256

theorem OMA.solution : type_of% @OMA.S_mo_127256.main := by
  intro V _ _ σ _ _ s A c K Kc
  have hmem (x : V) (t : ℝ) : (x, t) ∈ Kc ↔ ∀ i, s i (x - c) ≤ t - A c := by
    constructor
    · rintro ⟨p, hp, heq⟩ i
      injection heq with hx ht
      rw [← hx, ← ht]
      simpa using hp i
    · intro h
      refine ⟨(x - c, t - A c), h, ?_⟩
      simp [add_comm c, add_comm (A c)]
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(-s i, 1), ⟨rfl, ?_⟩, ?_⟩
    · intro x t
      simp [sub_eq_add_neg, add_comm]
    · intro n hn
      apply Prod.ext
      · apply LinearMap.ext
        intro x
        simpa using hn.2 x 0
      · exact hn.1
  · intro i
    refine ⟨rfl, fun x t => ?_⟩
    rw [LinearMap.neg_apply, one_mul, ← sub_eq_neg_add, sub_nonneg]
  · intro x
    obtain ⟨j, -, hj⟩ :=
      Finset.exists_max_image Finset.univ (fun i => s i (x - c)) Finset.univ_nonempty
    refine ⟨s j (x - c), ⟨Set.mem_range_self j, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hj i (Finset.mem_univ i)
    · intro t
      rw [hmem, add_comm (A c), ← le_sub_iff_add_le]
      exact ⟨fun h => h j, fun h i => (hj i (Finset.mem_univ i)).trans h⟩
