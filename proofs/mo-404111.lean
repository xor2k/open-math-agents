import OMAStatements.S_mo_404111

open OMA.S_mo_404111

theorem OMA.solution : type_of% @OMA.S_mo_404111.main := by
  refine ⟨?_, fun A K _ _ _ _ _ _ b hb => IsIntegrallyClosed.isIntegral_iff.mp hb⟩
  intro X Y _ _ _ f hf y uni
  have ne : (f ⁻¹' {y}).Nonempty := by
    obtain ⟨W, U, -, -, -, -, hUr, -, hy, -, -⟩ := uni Set.univ Filter.univ_mem
    have hr : IsClosed (Set.range f) := hf.isClosedMap.isClosed_range
    obtain ⟨x, hx⟩ := closure_minimal hUr hr hy
    exact ⟨x, hx⟩
  refine ⟨ne, ?_⟩
  have hK : IsCompact (f ⁻¹' {y}) := hf.isCompact_preimage isCompact_singleton
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed
    (by
      obtain ⟨x0, hx0⟩ := ne
      have : IsClosed ({y} : Set Y) := by
        have hx : f x0 = y := hx0
        have := hf.isClosedMap _ (isClosed_singleton (x := x0))
        rwa [Set.image_singleton, hx] at this
      exact this.preimage hf.continuous)]
  intro u v hu hv hsub huv
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨a, haF, hau⟩ := Set.not_subset.mp hcon.1
  obtain ⟨b, hbF, hbv⟩ := Set.not_subset.mp hcon.2
  have hav : a ∈ v := (hsub haF).resolve_left hau
  have hbu : b ∈ u := (hsub hbF).resolve_right hbv
  obtain ⟨O1, O2, h1, h2, s1, s2, d⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK.inter_right hu) (hK.inter_right hv) (huv.mono Set.inter_subset_right Set.inter_subset_right)
  have cover : f ⁻¹' {y} ⊆ O1 ∪ O2 := fun x hx =>
    (hsub hx).elim (fun h => Or.inl (s1 ⟨hx, h⟩)) (fun h => Or.inr (s2 ⟨hx, h⟩))
  have hV : (f '' (O1 ∪ O2)ᶜ)ᶜ ∈ nhds y := by
    refine (hf.isClosedMap _ (h1.union h2).isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, hxy⟩
    exact hx (cover hxy)
  obtain ⟨W, U, hW, hyW, hWV, hUW, hUr, hU, -, hinj, hdense⟩ := uni _ hV
  have hsubW : f ⁻¹' W ⊆ O1 ∪ O2 := by
    intro x hx
    by_contra h
    exact hWV hx ⟨x, h, rfl⟩
  have hpre : IsPreconnected (f ⁻¹' U) := by
    have hcl : IsClosedMap (U.restrictPreimage f) := hf.isClosedMap.restrictPreimage U
    have hbij : Function.Bijective (U.restrictPreimage f) := by
      constructor
      · intro p q h
        exact Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val h))
      · rintro ⟨z, hz⟩
        obtain ⟨x, rfl⟩ := hUr hz
        exact ⟨⟨x, hz⟩, rfl⟩
    let e := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
      (hf.continuous.restrictPreimage) hcl
    have : PreconnectedSpace U := Subtype.preconnectedSpace hU
    have : PreconnectedSpace (f ⁻¹' U) := by
      refine ⟨?_⟩
      have h := e.symm.surjective.range_eq
      rw [← h]
      exact isPreconnected_range e.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.mpr this
  have hUsub : f ⁻¹' U ⊆ O1 ∪ O2 := (Set.preimage_mono hUW).trans hsubW
  have aW : a ∈ f ⁻¹' W := by
    change f a ∈ W
    rw [show f a = y from haF]; exact hyW
  have bW : b ∈ f ⁻¹' W := by
    change f b ∈ W
    rw [show f b = y from hbF]; exact hyW
  have meets : ∀ (O : Set X), IsOpen O → ∀ x ∈ O, x ∈ f ⁻¹' W → (O ∩ f ⁻¹' U).Nonempty :=
    fun O hO x hxO hxW => mem_closure_iff.mp (hdense hxW) O hO hxO
  rcases hpre.subset_or_subset h1 h2 d hUsub with h | h
  · obtain ⟨x, hx2, hxU⟩ := meets O2 h2 a (s2 ⟨haF, hav⟩) aW
    exact Set.disjoint_left.mp d (h hxU) hx2
  · obtain ⟨x, hx1, hxU⟩ := meets O1 h1 b (s1 ⟨hbF, hbu⟩) bW
    exact Set.disjoint_left.mp d hx1 (h hxU)
