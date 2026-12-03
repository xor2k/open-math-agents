import OMAStatements.S_mo_343379

open OMA.S_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  constructor
  · intro h
    have hinj : Function.Injective f := by
      intro a b hab
      have ha : a ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hb : b ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = f a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
      exact Finset.card_le_one.mp (h (f a)) a ha b hb
    refine ⟨hinj, ?_⟩
    first
    | exact Finite.surjective_of_injective hinj
    | exact Finite.surjective_of_injective f hinj
    | exact Finite.injective_iff_surjective.mp hinj
    | exact (Finite.injective_iff_surjective f).mp hinj
    | exact?
  · intro h y
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact h.1 ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
