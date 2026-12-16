import OMAStatements.S_mo_154432

open OMA.S_mo_154432

theorem OMA.solution : type_of% @OMA.S_mo_154432.main := by
  intro n k v t hv
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨SimpleGraph.Coloring.mk (fun p => Classical.choose (hA p)) ?_⟩
    rintro p q ⟨j, hp, hq, hne⟩ hEq
    have hp' := Classical.choose_spec (hA p) ⟨j, hp⟩
    have hq' := Classical.choose_spec (hA q) ⟨j, hq⟩
    rw [hEq] at hp'
    exact hne (hp'.symm.trans hq')
  · rintro ⟨c⟩
    classical
    refine ⟨fun i j =>
      if h : ∃ p : Interaction k v t, c p = i ∧ j ∈ p.cols then
        (Classical.choose h).symbol ⟨j, (Classical.choose_spec h).2⟩
      else
        ⟨0, hv⟩, ?_⟩
    intro p
    refine ⟨c p, ?_⟩
    rintro ⟨j, hj⟩
    have h : ∃ q : Interaction k v t, c q = c p ∧ j ∈ q.cols := ⟨p, rfl, hj⟩
    simp only [dif_pos h]
    by_contra hne
    exact c.valid ⟨j, (Classical.choose_spec h).2, hj, hne⟩ (Classical.choose_spec h).1
