import OMAStatements.S_mo_474480

open Set Topology OMA.S_mo_474480

namespace OrbitCover

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

private lemma descend {U : Set X} (h : IsEquivariantCategorical G U) :
    IsCategorical (Quotient.mk (MulAction.orbitRel G X) '' U) := by
  let q := Quotient.mk (MulAction.orbitRel G X)
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  obtain ⟨ho, hi, a, H, hc, he, h0, h1⟩ := h
  let p : U → ↥(q '' U) := fun x => ⟨q x.val, mem_image_of_mem q x.property⟩
  have hp : IsOpenQuotientMap p := by
    refine ⟨?_, (hq.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · exact (hq.isOpenMap.domRestrict ho).codRestrict
        (s := q '' U) (fun x => mem_image_of_mem q x.property)
  choose s hs using hp.surjective
  let K : unitInterval × ↥(q '' U) → MulAction.orbitRel.Quotient G X :=
    fun z => q (H (z.1, s z.2))
  have liftK (t : unitInterval) (x : U) : K (t, p x) = q (H (t, x)) := by
    have e : q (s (p x)).val = q x.val := congrArg Subtype.val (hs (p x))
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact e))
    have hm := hi g x.val x.property
    have es : s (p x) = (⟨g • x.val, hm⟩ : U) := Subtype.ext hg.symm
    change q (H (t, s (p x))) = _
    rw [es, he g t x hm]
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
  refine ⟨hq.isOpenMap U ho, q a, K, ?_, ?_, ?_⟩
  · have hprod := (IsOpenQuotientMap.id (X := unitInterval)).prodMap hp
    apply hprod.isQuotientMap.continuous_iff.mpr
    have eq : K ∘ Prod.map (id : unitInterval → unitInterval) p = q ∘ H :=
      funext fun z => liftK z.1 z.2
    rw [eq]
    exact hq.continuous.comp hc
  · intro y
    change q (H (0, s y)) = y.val
    rw [h0]
    exact congrArg Subtype.val (hs y)
  · intro y
    obtain ⟨g, hg⟩ := h1 (s y)
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨g, hg.symm⟩))

end OrbitCover

theorem OMA.solution : type_of% @OMA.S_mo_474480.main := by
  intro G _ X _ _ _
  unfold equivariantLSCategory lsCategory
  apply le_sInf
  rintro k ⟨n, U, hk, hu, hcov⟩
  let q := Quotient.mk (MulAction.orbitRel G X)
  apply sInf_le
  refine ⟨n, fun i => q '' U i, hk, fun i => OrbitCover.descend (hu i), ?_⟩
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i by rw [hcov]; trivial)
  exact mem_iUnion.mpr ⟨i, x, hi, rfl⟩
