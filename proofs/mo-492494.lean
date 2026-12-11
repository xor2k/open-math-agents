import OMAStatements.S_mo_492494

namespace OMA.Counterexample492494

open CategoryTheory Opposite OMA.S_mo_492494
open scoped TensorProduct

universe u

private abbrev X := ULift.{u + 1} (ℕ →₀ ℤ)
private abbrev Y := Integers.{u}
private abbrev T := X.{u} ⊗[Integers.{u}] Y.{u}

local instance : TopologicalSpace X.{u} := ⊥
local instance : DiscreteTopology X.{u} := ⟨rfl⟩
local instance : TopologicalSpace Y.{u} := ⊤
local instance : IndiscreteTopology Y.{u} := ⟨rfl⟩

local instance : FirstCountableTopology Y.{u} where
  nhds_generated_countable y := by
    change (@nhds Y.{u} ⊤ y).IsCountablyGenerated
    rw [nhds_top]
    infer_instance

noncomputable local instance : TopologicalSpace T.{u} :=
  (projectiveTopology X.{u} Y.{u}).toTopologicalSpace

private noncomputable abbrev unitor := TensorProduct.rid Integers.{u} X.{u}

local instance : IndiscreteTopology T.{u} := by
  apply TopologicalSpace.indiscrete_iff_forall_inseparable.mpr
  suffices h : ∀ t : T.{u}, Inseparable t 0 by
    exact fun a b ↦ (h a).trans (h b).symm
  intro t
  let x := unitor.{u} t
  have ht : x ⊗ₜ[Integers.{u}] (1 : Y.{u}) = t := by
    rw [← TensorProduct.rid_symm_apply]
    exact unitor.{u}.symm_apply_apply t
  have hc : Continuous (fun y : Y.{u} ↦ x ⊗ₜ[Integers.{u}] y) :=
    (AddGroupTopology.coinduced_continuous (pureTensor (X := X.{u}) (Y := Y.{u}))).comp
      (continuous_const.prodMk continuous_id)
  have h : Inseparable (1 : Y.{u}) 0 :=
    TopologicalSpace.indiscrete_iff_forall_inseparable.mp
      (inferInstance : IndiscreteTopology Y.{u}) _ _
  simpa only [ht, TensorProduct.tmul_zero] using h.map hc

private def used (S : CompHaus.{u}) (f : C(S, T.{u})) : Set ℕ :=
  {n | ∃ s : S, (unitor.{u} (f s)).down n ≠ 0}

private noncomputable abbrev sectionImage (S : CompHaus.{u}) :
    C(S, X.{u}) ⊗[Integers.{u}] C(S, Y.{u}) →ₗ[Integers.{u}] C(S, T.{u}) :=
  ((presheafComparison X.{u} Y.{u}).app (op S)).hom

private lemma finite_used (S : CompHaus.{u})
    (t : C(S, X.{u}) ⊗[Integers.{u}] C(S, Y.{u})) :
    (used S (sectionImage S t)).Finite := by
  classical
  induction t using TensorProduct.induction_on with
  | zero =>
    convert Set.finite_empty using 1
    ext n
    rw [map_zero]
    simp [used]
  | tmul f g =>
    have hfin : (Set.range f).Finite := isCompact_iff_finite.mp (isCompact_range f.continuous)
    refine (hfin.biUnion (t := fun x ↦ (↑x.down.support : Set ℕ))
      (fun x _ ↦ x.down.support.finite_toSet)).subset ?_
    rintro n ⟨s, hs⟩
    refine Set.mem_iUnion₂.mpr ⟨f s, ⟨s, rfl⟩, Finsupp.mem_support_iff.mpr ?_⟩
    intro hz
    apply hs
    change (unitor.{u} (f s ⊗ₜ[Integers.{u}] g s)).down n = 0
    rw [TensorProduct.rid_tmul]
    change ((g s).down • (f s).down) n = 0
    rw [Finsupp.smul_apply, hz, smul_zero]
  | add a b ha hb =>
    refine (ha.union hb).subset ?_
    rintro n ⟨s, hs⟩
    by_contra hn
    have hna : n ∉ used S (sectionImage S a) :=
      fun ha' ↦ hn (Or.inl ha')
    have hnb : n ∉ used S (sectionImage S b) :=
      fun hb' ↦ hn (Or.inr hb')
    have hz₁ : (unitor.{u} (sectionImage S a s)).down n = 0 :=
      not_ne_iff.mp (fun h ↦ hna ⟨s, h⟩)
    have hz₂ : (unitor.{u} (sectionImage S b s)).down n = 0 :=
      not_ne_iff.mp (fun h ↦ hnb ⟨s, h⟩)
    apply hs
    change (unitor.{u} (sectionImage S (a + b) s)).down n = 0
    rw [map_add, ContinuousMap.add_apply, map_add]
    change (unitor.{u} (sectionImage S a s)).down n +
      (unitor.{u} (sectionImage S b s)).down n = 0
    rw [hz₁, hz₂, add_zero]

private lemma locally_surjective [IsIso (comparison X.{u} Y.{u})] :
    Presheaf.IsLocallySurjective TopologyOfTests.{u} (presheafComparison X.{u} Y.{u}) := by
  let adj := sheafificationAdjunction TopologyOfTests.{u} (ModuleCat.{u + 1} Integers.{u})
  have h := (adj.homEquiv (presheafTensor (continuousSections X.{u}) (continuousSections Y.{u}))
    (projectiveCondensation X.{u} Y.{u})).apply_symm_apply (presheafComparison X.{u} Y.{u})
  change (adj.homEquiv _ _) (comparison X.{u} Y.{u}) = _ at h
  rw [Adjunction.homEquiv_unit] at h
  rw [← h]
  change Presheaf.IsLocallySurjective _
    (toSheafify _ _ ≫ (sheafToPresheaf _ _).map (comparison X.{u} Y.{u}))
  rw [Presheaf.comp_isLocallySurjective_iff]
  infer_instance

private lemma finite_of_locally_surjective
    [Presheaf.IsLocallySurjective TopologyOfTests.{u} (presheafComparison X.{u} Y.{u})]
    (S : CompHaus.{u}) (f : C(S, T.{u})) : (used S f).Finite := by
  classical
  obtain ⟨α, hα, Z, π, hπ, hlift⟩ :=
    (coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily _).mp
      (Presheaf.imageSieve_mem TopologyOfTests.{u} (presheafComparison X.{u} Y.{u}) f)
  let : Finite α := hα
  have hsurj := ((CompHaus.effectiveEpiFamily_tfae Z π).out 0 2).mp hπ
  have hcover (a : α) : (used (Z a) (f.comp (π a).hom.hom)).Finite := by
    obtain ⟨t, ht⟩ := hlift a
    change (presheafComparison X.{u} Y.{u}).app (op (Z a)) t =
      f.comp (π a).hom.hom at ht
    rw [← ht]
    exact finite_used (Z a) t
  refine (Set.finite_iUnion hcover).subset ?_
  rintro n ⟨s, hs⟩
  obtain ⟨a, z, hz⟩ := hsurj s
  refine Set.mem_iUnion.mpr ⟨a, z, ?_⟩
  change (unitor.{u} (f (π a z))).down n ≠ 0
  rwa [hz]

private abbrev test := CompHaus.of (OnePoint (ULift.{u} ℕ))

private noncomputable def counterSection : C(test.{u}, T.{u}) where
  toFun s := match s with
    | OnePoint.infty => 0
    | OnePoint.some n => unitor.{u}.symm ⟨Finsupp.single n.down 1⟩
  continuous_toFun := continuous_of_indiscreteTopology

private lemma counterSection_used : used test.{u} counterSection.{u} = Set.univ := by
  ext n
  simp only [Set.mem_univ, iff_true]
  refine ⟨OnePoint.some (ULift.up n), ?_⟩
  change (unitor.{u} (unitor.{u}.symm ⟨Finsupp.single n 1⟩)).down n ≠ 0
  rw [LinearEquiv.apply_symm_apply, Finsupp.single_eq_same]
  exact one_ne_zero

private lemma not_iso : ¬ IsIso (comparison X.{u} Y.{u}) := by
  intro h
  let := locally_surjective.{u}
  have hf := finite_of_locally_surjective test.{u} counterSection.{u}
  rw [counterSection_used, Set.finite_univ_iff] at hf
  let : Finite ℕ := hf
  exact not_finite ℕ

private lemma refute (h : ∀ (A B : Type (u + 1)) [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
    [CompactlyGeneratedSpace A] [CompactlyGeneratedSpace B] [CompactlyGeneratedSpace (A × B)],
    IsIso (comparison A B)) : False := by
  have hx : CompactlyGeneratedSpace X.{u} := inferInstance
  have hy : CompactlyGeneratedSpace Y.{u} := inferInstance
  have hxy : CompactlyGeneratedSpace (X.{u} × Y.{u}) := inferInstance
  exact not_iso.{u} (@h X.{u} Y.{u} _ _ _ _ _ _ hx hy hxy)

end OMA.Counterexample492494

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492494.main) :=
  OMA.Counterexample492494.refute
