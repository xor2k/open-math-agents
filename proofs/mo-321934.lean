import OMAStatements.S_mo_321934

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.FiniteClosedPoints

private theorem closedImmersion_desc {s : Type u} [Finite s]
    {X : Scheme.{u}} {k : Type u} [Field k]
    (p : s → X) (hp : Function.Injective p)
    (hc : ∀ a, IsClosed ({p a} : Set X))
    (g : s → (Spec (CommRingCat.of k) ⟶ X))
    (hg : ∀ a y, g a y = p a) (hi : ∀ a, IsClosedImmersion (g a)) :
    IsClosedImmersion (Sigma.desc g) ∧ Set.range (Sigma.desc g) = Set.range p := by
  let A : s → Scheme := fun _ ↦ Spec (CommRingCat.of k)
  let j : (∐ A) ⟶ X := Sigma.desc g
  have hj (a : s) (y : A a) : j (Sigma.ι A a y) = p a := by
    change (Sigma.ι A a ≫ j) y = p a
    rw [show j = Sigma.desc g from rfl, Sigma.ι_desc]
    exact hg a y
  have hr : Set.range j = Set.range p := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨a, y⟩, rfl⟩ := (sigmaMk A).surjective z
      rw [sigmaMk_mk, hj]
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Sigma.ι A a (IsLocalRing.closedPoint k), hj a _⟩
  have hjinj : Function.Injective j := by
    intro z₁ z₂ h
    obtain ⟨⟨a, y⟩, rfl⟩ := (sigmaMk A).surjective z₁
    obtain ⟨⟨b, z⟩, rfl⟩ := (sigmaMk A).surjective z₂
    simp only [sigmaMk_mk, hj] at h
    have hab := hp h
    subst b
    rw [show y = z from Subsingleton.elim _ _]
  have hclosed : Topology.IsClosedEmbedding j := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap j.continuous hjinj ?_
    intro K _
    have hsub : j '' K ⊆ Set.range p := hr ▸ Set.image_subset_range j K
    have hf : (j '' K).Finite := (Set.finite_range p).subset hsub
    rw [← Set.biUnion_of_singleton (j '' K)]
    exact hf.isClosed_biUnion (fun x hx ↦ by
      obtain ⟨a, rfl⟩ := hsub hx
      exact hc a)
  have : SurjectiveOnStalks j :=
    IsZariskiLocalAtSource.sigmaDesc (fun a ↦ (hi a).toSurjectiveOnStalks)
  exact ⟨⟨hclosed⟩, hr⟩

end OMA.FiniteClosedPoints

theorem OMA.solution : type_of% @OMA.S_mo_321934.main := by
  intro k _ _ X C D f _ c d _ _ hfin hclosed
  let S := Set.range c ∩ Set.range d
  let _ : Finite S := hfin.to_subtype
  let A : S → Scheme := fun _ ↦ Spec (CommRingCat.of k)
  let g : ∀ a, A a ⟶ X := fun a ↦ pointOfClosedPoint f a.1 (hclosed a.1 a.2)
  let j : (∐ A) ⟶ X := Sigma.desc g
  have hgj (a : S) : IsClosedImmersion (g a) := by
    have : IsClosedImmersion (X.fromSpecResidueField a.1) :=
      isClosed_singleton_iff_isClosedImmersion.mp (hclosed a.1 a.2)
    dsimp [g, pointOfClosedPoint]
    infer_instance
  have hj := OMA.FiniteClosedPoints.closedImmersion_desc (fun a : S ↦ a.1)
    Subtype.val_injective (fun a ↦ hclosed a.1 a.2) g
    (fun a y ↦ pointOfClosedPoint_apply f a.1 (hclosed a.1 a.2) y) hgj
  have : IsClosedImmersion j := hj.1
  have hr : Set.range j = S := hj.2.trans Subtype.range_coe
  let Z : Scheme := Spec (CommRingCat.of (S → k))
  let e : (∐ A) ≅ Z := asIso (sigmaSpec (fun _ : S ↦ CommRingCat.of k))
  let i : Z ⟶ X := e.inv ≫ j
  refine ⟨Z, i, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [i]
    infer_instance
  · dsimp [Z]
    infer_instance
  · have hs : Function.Surjective e.inv :=
      (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e.symm)).surjective
    change Set.range (j ∘ e.inv) = S
    exact hs.range_comp j |>.trans hr
  · let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    intro U
    let _ := IsLocallyNoetherian.component_noetherian U
    exact IsNoetherian.noetherian _
  · have hif : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (S → k))) := by
      rw [show i = e.inv ≫ j from rfl, Category.assoc, Iso.inv_comp_eq]
      refine Sigma.hom_ext _ _ fun a ↦ ?_
      rw [show j = Sigma.desc g from rfl, Sigma.ι_desc_assoc]
      dsimp [g, e]
      rw [pointOfClosedPoint_comp, ι_sigmaSpec_assoc, ← Spec.map_comp]
      have hcomp : CommRingCat.ofHom (algebraMap k (S → k)) ≫
          CommRingCat.ofHom (Pi.evalRingHom (fun _ : S ↦ k) a) = 𝟙 (CommRingCat.of k) := by
        ext t
        rfl
      rw [hcomp, Spec.map_id]
    letI : Algebra k Γ(Z, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ f).appTop).hom.toAlgebra
    let algIso : Γ(Z, ⊤) ≃ₐ[k] (S → k) :=
      { (Scheme.ΓSpecIso (CommRingCat.of (S → k))).commRingCatIsoToRingEquiv with
        commutes' := fun a ↦ by
          change (Scheme.ΓSpecIso (CommRingCat.of (S → k))).hom
            (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (i ≫ f).appTop).hom a) =
            algebraMap k (S → k) a
          rw [hif]
          have hnat : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
              (Spec.map (CommRingCat.ofHom (algebraMap k (S → k)))).appTop) ≫
              (Scheme.ΓSpecIso (CommRingCat.of (S → k))).hom =
              CommRingCat.ofHom (algebraMap k (S → k)) := by
            rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hnat) a }
    rw [algIso.toLinearEquiv.finrank_eq]
    letI := Fintype.ofFinite S
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
