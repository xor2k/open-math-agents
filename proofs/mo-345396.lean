import OMAStatements.S_mo_345396
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_345396.main := by
  intro X Y _ _ _ _ _ _ _ _ f hf
  have h1 : Function.Injective (OMA.S_mo_345396.HZero f hf) ↔ Function.Surjective f := by
    constructor
    · intro h y
      by_contra hy
      obtain ⟨V, hV, hyV, hVs⟩ := compact_exists_isClopen_in_isOpen
        (isCompact_range hf).isClosed.isOpen_compl (show y ∈ (range f)ᶜ from hy)
      have h2 : (⟨V, hV⟩ : {s : Set Y // IsClopen s}) = ⟨∅, isClopen_empty⟩ := by
        apply h
        apply Subtype.ext
        change f ⁻¹' V = f ⁻¹' ∅
        ext x
        exact ⟨fun hx => hVs hx ⟨x, rfl⟩, fun hx => hx.elim⟩
      have h3 : V = ∅ := congrArg Subtype.val h2
      rw [h3] at hyV
      exact hyV
    · intro h s t hst
      exact Subtype.ext (h.preimage_injective (congrArg Subtype.val hst))
  have h2 : Function.Surjective (OMA.S_mo_345396.HZero f hf) ↔ Function.Injective f := by
    constructor
    · intro h x x' hx
      by_contra hne
      obtain ⟨U, hU, hxU, hUs⟩ := compact_exists_isClopen_in_isOpen
        (isOpen_compl_singleton (x := x')) (show x ∈ ({x'} : Set X)ᶜ from hne)
      obtain ⟨V, hV⟩ := h ⟨U, hU⟩
      have hV' : f ⁻¹' V.val = U := congrArg Subtype.val hV
      rw [← hV'] at hxU hUs
      have h4 : x' ∈ f ⁻¹' V.val := by
        change f x' ∈ V.val
        rw [← hx]
        exact hxU
      exact hUs h4 rfl
    · rintro h ⟨S, hS⟩
      have hO : IsOpen (f '' Sᶜ)ᶜ :=
        (hS.compl.isClosed.isCompact.image hf).isClosed.isOpen_compl
      have key : ∃ V, IsClopen V ∧ f '' S ⊆ V ∧ V ⊆ (f '' Sᶜ)ᶜ := by
        refine (hS.isClosed.isCompact.image hf).induction_on
          (p := fun K => ∃ V, IsClopen V ∧ K ⊆ V ∧ V ⊆ (f '' Sᶜ)ᶜ) ?_ ?_ ?_ ?_
        · exact ⟨∅, isClopen_empty, Subset.rfl, empty_subset _⟩
        · rintro s t hst ⟨V, a, b, c⟩
          exact ⟨V, a, hst.trans b, c⟩
        · rintro s t ⟨V, a, b, c⟩ ⟨W, a', b', c'⟩
          exact ⟨V ∪ W, a.union a', union_subset_union b b', union_subset c c'⟩
        · rintro _ ⟨x, hx, rfl⟩
          have hm : f x ∈ (f '' Sᶜ)ᶜ := by
            rintro ⟨z, hz, hzx⟩
            exact hz (h hzx ▸ hx)
          obtain ⟨V, hV, hxV, hVs⟩ := compact_exists_isClopen_in_isOpen hO hm
          exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.isOpen.mem_nhds hxV), V, hV,
            Subset.rfl, hVs⟩
      obtain ⟨V, hV, hSV, hVs⟩ := key
      refine ⟨⟨V, hV⟩, Subtype.ext ?_⟩
      change f ⁻¹' V = S
      ext x
      constructor
      · intro hx
        by_contra hxS
        exact hVs hx ⟨x, hxS, rfl⟩
      · intro hx
        exact hSV ⟨x, hx, rfl⟩
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro h
    have hb : Function.Bijective f := ⟨h2.1 h.2, h1.1 h.1⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, rfl⟩
  · rintro ⟨e, he⟩
    exact ⟨h1.2 (he ▸ e.surjective), h2.2 (he ▸ e.injective)⟩
