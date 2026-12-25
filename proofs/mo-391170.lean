import OMAStatements.S_mo_391170

open OMA.S_mo_391170

theorem OMA.solution : type_of% @OMA.S_mo_391170.main := by
  intro X Y _ _ S f Z1 Z2 W
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hnd
      refine ⟨closure S, isClosed_closure, subset_closure, ?_⟩
      intro heq
      exact hnd (dense_iff_closure_eq.mpr heq)
    · rintro ⟨Z, hZc, hSZ, hZne⟩ hd
      have hcl : closure S ⊆ Z := closure_minimal hSZ hZc
      rw [dense_iff_closure_eq.mp hd] at hcl
      exact hZne (Set.univ_subset_iff.mp hcl)
  · intro hnd
    refine ⟨isClosed_closure, subset_closure, ?_, fun Z hZc hSZ => closure_minimal hSZ hZc⟩
    intro heq
    exact hnd (dense_iff_closure_eq.mpr heq)
  · intro hirr h1 h2 hne1 hne2 hunion
    have hne1' : (Set.univ ∩ Z1ᶜ).Nonempty := by
      rw [Set.univ_inter]
      exact Set.nonempty_compl.mpr hne1
    have hne2' : (Set.univ ∩ Z2ᶜ).Nonempty := by
      rw [Set.univ_inter]
      exact Set.nonempty_compl.mpr hne2
    obtain ⟨x, _, hx1, hx2⟩ :=
      (IrreducibleSpace.isIrreducible_univ (X := X)).2 Z1ᶜ Z2ᶜ h1.isOpen_compl h2.isOpen_compl hne1' hne2'
    have hmem : x ∈ Z1 ∪ Z2 := by rw [hunion]; trivial
    exact hmem.elim hx1 hx2
  · intro hcont hsurj hWc hWne hsub
    refine ⟨hWc.preimage hcont, fun x hx => hsub ⟨x, hx, rfl⟩, ?_⟩
    intro heq
    apply hWne
    ext y
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨x, rfl⟩ := hsurj y
      have : x ∈ f ⁻¹' W := by rw [heq]; trivial
      exact this
