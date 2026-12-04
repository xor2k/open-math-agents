import OMAStatements.S_mo_423039
open OMA.S_mo_423039
open Set Filter Topology

lemma compact_finset_union {X I : Type*} [TopologicalSpace X] (F : Finset I)
    (L : I → Set X) (hL : ∀ i, IsCompact (L i)) : IsCompact (⋃ i ∈ F, L i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have he : (⋃ j ∈ insert i F, L j) = L i ∪ ⋃ j ∈ F, L j := by
      ext w
      simp only [mem_iUnion, mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, hw⟩
        rcases hj with rfl | hj
        · exact Or.inl hw
        · exact Or.inr ⟨j, hj, hw⟩
      · rintro (hw | ⟨j, hj, hw⟩)
        · exact ⟨i, Or.inl rfl, hw⟩
        · exact ⟨j, Or.inr hj, hw⟩
    rw [he]
    exact (hL i).union ih

theorem OMA.solution : type_of% @OMA.S_mo_423039.main := by
  classical
  intro O A Q _ _ _ _ _ s t q ht hp hq hsurj horbit
  have hc : ∀ x : O, ∃ K : Set O, IsCompact K ∧ x ∈ interior K := by
    intro x
    have hh := exists_compact_mem_nhds x
    simpa [mem_interior_iff_mem_nhds] using hh
  choose L hL hxL using hc
  let V : O → Set Q := fun x => q '' interior (L x)
  have ho : ∀ x, IsOpen (V x) := fun x => hq _ isOpen_interior
  have hcov : (univ : Set Q) ⊆ ⋃ x, V x := by
    intro z hz
    obtain ⟨x, rfl⟩ := hsurj z
    exact mem_iUnion.mpr ⟨x, x, hxL x, rfl⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V ho hcov
  let K : Set O := ⋃ i ∈ F, L i
  have hK : IsCompact K := by
    exact compact_finset_union F L hL
  have hs : Continuous s := continuous_fst.comp hp.continuous
  refine ⟨K, hK, ?_, ?_⟩
  · exact hp.isCompact_preimage (hK.prod hK)
  · intro x
    have hmem : q x ∈ ⋃ i ∈ F, V i := hF (mem_univ _)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    obtain ⟨hiF, z, hz, heq⟩ := mem_iUnion.mp hi
    have hzin : z ∈ interior K := interior_mono (by
      intro w hw
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiF, hw⟩⟩) hz
    obtain ⟨a, ha, hat⟩ := (horbit z x).mp heq
    unfold IsLocalHomeomorph at ht
    obtain ⟨e, hae, hte⟩ := ht a
    let W : Set A := e.source ∩ s ⁻¹' interior K
    have hW : IsOpen W := e.open_source.inter (isOpen_interior.preimage hs)
    have hsub : W ⊆ e.source := inter_subset_left
    let U : Set O := e '' W
    have hU : IsOpen U := by
      first
      | exact e.isOpen_image_of_subset_source hsub hW
      | exact e.isOpen_image_of_subset_source hW hsub
      | exact (e.isOpen_image_iff_of_subset_source hsub).2 hW
      | exact?
    have hxa : e a = x := by rw [← hte, hat]
    have hsain : a ∈ s ⁻¹' interior K := by
      change s a ∈ interior K
      rw [ha]
      exact hzin
    have hx : x ∈ U := ⟨a, ⟨hae, hsain⟩, hxa⟩
    have htU : U ⊆ e.target := by
      rintro y ⟨b, hb, rfl⟩
      exact e.map_source (hsub hb)
    have hVal : ∀ y : U, e.symm y.1 ∈ W := by
      rintro ⟨y, b, hb, rfl⟩
      change e.symm (e b) ∈ W
      rw [e.left_inv (hsub hb)]
      exact hb
    have hcont : Continuous (fun y : U => e.symm y.1) :=
      continuousOn_iff_continuous_domRestrict.mp (e.symm.continuousOn.mono htU)
    refine ⟨U, hU, hx, ⟨fun y => ⟨e.symm y.1, interior_subset (hVal y).2⟩,
      hcont.subtype_mk _, ?_⟩⟩
    intro y
    change t (e.symm y.1) = y.1
    rw [hte]
    exact e.right_inv (htU y.2)
