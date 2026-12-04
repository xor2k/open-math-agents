import OMAStatements.S_mo_191594

open OMA.S_mo_191594
open Set Topology

lemma oma191594_compact_open {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] {x : X} {N : Set X}
    (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ C : Set X, IsOpen C ∧ IsCompact C ∧ x ∈ C ∧ C ⊆ N := by
  obtain ⟨K, hxK, hKN, hKc⟩ :=
    LocallyCompactSpace.local_compact_nhds x N (hN.mem_nhds hxN)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hxKi : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hxK
  let k : K := ⟨x, interior_subset hxKi⟩
  let I : Set K := Subtype.val ⁻¹' interior K
  have hI : IsOpen I := isOpen_interior.preimage continuous_subtype_val
  have hkI : k ∈ I := hxKi
  obtain ⟨D, hD, hkD, hDI⟩ :=
    (isTopologicalBasis_isClopen (X := K)).mem_nhds_iff.mp (hI.mem_nhds hkI)
  have hc : IsClopen D := hD
  obtain ⟨O, hO, hOD⟩ := isOpen_induced_iff.mp hc.2
  have himg : (Subtype.val : K → X) '' D = O ∩ interior K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rw [← hOD] at hw; exact hw, hDI hw⟩
    · rintro ⟨hzO, hzI⟩
      exact ⟨⟨z, interior_subset hzI⟩, by rw [← hOD]; exact hzO, rfl⟩
  refine ⟨Subtype.val '' D, ?_, hc.1.isCompact.image continuous_subtype_val,
    ⟨k, hkD, rfl⟩, ?_⟩
  · rw [himg]
    exact hO.inter isOpen_interior
  · rintro _ ⟨w, _, rfl⟩
    exact hKN w.property

lemma oma191594_open_image {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (ho : IsOpenMap f) (hsurj : Function.Surjective f)
    (hAH : ∀ A : Set X, IsClosed A → A.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ A).Nonempty ∧ T2Space ↥(U ∩ A)) :
    TotallyDisconnectedSpace Y := by
  classical
  constructor
  intro s _ hs a ha b hb
  by_contra hab
  let F : Set Y := closure s
  let : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.mp hs.closure
  let A : Set X := f ⁻¹' F
  have hA : IsClosed A := isClosed_closure.preimage hf
  have hneA : A.Nonempty := by
    obtain ⟨z, hz⟩ := hsurj a
    refine ⟨z, ?_⟩
    change f z ∈ closure s
    rw [hz]
    exact subset_closure ha
  obtain ⟨U, hU, ⟨x₀, hx₀⟩, hT2⟩ := hAH A hA hneA
  let : T2Space ↥(U ∩ A) := hT2
  let i : ↥(U ∩ A) → A := inclusion inter_subset_right
  have hi : IsOpenEmbedding i := by
    refine ⟨IsEmbedding.inclusion inter_subset_right, ?_⟩
    change IsOpen (range (inclusion (inter_subset_right : U ∩ A ⊆ A)))
    rw [range_inclusion]
    have he : {z : A | (z : X) ∈ U ∩ A} = Subtype.val ⁻¹' U := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, z.property⟩⟩
    rw [he]
    exact hU.preimage continuous_subtype_val
  let : LocallyCompactSpace A := hA.locallyCompactSpace
  let : LocallyCompactSpace ↥(U ∩ A) := hi.locallyCompactSpace
  let p : ↥(U ∩ A) → F := F.restrictPreimage f ∘ i
  have hp : Continuous p := hf.restrictPreimage.comp hi.continuous
  have hop : IsOpenMap p := (ho.restrictPreimage F).comp hi.isOpenMap
  let x : ↥(U ∩ A) := ⟨x₀, hx₀⟩
  let a' : F := ⟨a, subset_closure ha⟩
  let b' : F := ⟨b, subset_closure hb⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hy : ∃ y : F, p x ≠ y := by
    by_cases h : p x = a'
    · exact ⟨b', h ▸ hab'⟩
    · exact ⟨a', h⟩
  obtain ⟨y, hy⟩ := hy
  have hv : IsOpen (p ⁻¹' ({y} : Set F)ᶜ) :=
    isClosed_singleton.isOpen_compl.preimage hp
  have hxv : x ∈ p ⁻¹' ({y} : Set F)ᶜ := by simpa using hy
  obtain ⟨C, hCo, hCc, hxC, hCV⟩ := oma191594_compact_open hv hxv
  have hcl : IsClopen (p '' C) := ⟨(hCc.image hp).isClosed, hop C hCo⟩
  have hfull := hcl.eq_univ ⟨p x, mem_image_of_mem p hxC⟩
  have hyimg : y ∈ p '' C := by rw [hfull]; exact mem_univ y
  obtain ⟨z, hz, heq⟩ := hyimg
  exact hCV hz (mem_singleton_iff.mpr heq)

lemma oma191594_orbit_open (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) := by
  let q : X → Quotient (MulAction.orbitRel G X) := Quotient.mk (MulAction.orbitRel G X)
  change IsOpenMap q
  intro V hV
  have he : q ⁻¹' (q '' V) = ⋃ g : G, (fun x : X => g • x) '' V := by
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      have h' := (Quotient.eq (r := MulAction.orbitRel G X)).mp h.symm
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h')
      exact mem_iUnion.mpr ⟨g, y, hy, hg⟩
    · intro hx
      obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.mp hx
      refine ⟨y, hy, ?_⟩
      exact (Quotient.sound (MulAction.orbitRel_apply.mpr
        (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))).symm
  apply isOpen_coinduced.mpr
  change IsOpen (q ⁻¹' (q '' V))
  rw [he]
  exact isOpen_iUnion fun g => isOpenMap_smul g V hV

theorem OMA.solution : type_of% @OMA.S_mo_191594.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ _ _ hAH
  exact oma191594_open_image isQuotientMap_quotient_mk'.continuous
    (oma191594_orbit_open G X) Quotient.mk_surjective hAH
