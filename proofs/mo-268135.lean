import OMAStatements.S_mo_268135

open CategoryTheory TopologicalSpace TopCat AlgebraicGeometry

namespace OMA.S_mo_268135.Solution

private lemma stalkMap_inclusionData_isIso (X : Scheme) (S : Set X) (x : TopCat.of S) :
    IsIso ((inclusionData X S).stalkMap x) := by
  let f : TopCat.of S ⟶ (hull X S).toTopCat := subsetToHull X S
  let F : (hull X S).toTopCat.Presheaf CommRingCat := (hull X S).presheaf
  let G : (TopCat.of S).Presheaf CommRingCat := subspacePresheaf X S
  let G' : (TopCat.of S).Presheaf CommRingCat := (subspaceRinged X S).presheaf
  let σ : G ⟶ G' := CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of S)) G
  have hnat : (TopCat.Presheaf.stalkFunctor CommRingCat (f x)).map
      ((TopCat.Presheaf.pushforward CommRingCat f).map σ) ≫
      G'.stalkPushforward CommRingCat f x =
      G.stalkPushforward CommRingCat f x ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map σ := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hx
    erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ]
    erw [TopCat.Presheaf.stalkPushforward_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ]
    rfl
  have h1 : IsIso ((TopCat.Presheaf.stalkPullbackIso CommRingCat f F x).hom) := inferInstance
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map σ) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
  change IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat (f x)).map
      (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app F) ≫
        (TopCat.Presheaf.pushforward CommRingCat f).map σ) ≫
      G'.stalkPushforward CommRingCat f x)
  rw [Functor.map_comp]
  erw [Category.assoc, hnat, ← Category.assoc]
  exact IsIso.comp_isIso' h1 h2

private lemma locality_all (X : Scheme) (S : Set X) : Locality X S := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have : IsIso ((inclusionData X S).stalkMap x) := stalkMap_inclusionData_isIso X S x
    exact (asIso ((inclusionData X S).stalkMap x)).commRingCatIsoToRingEquiv.isLocalRing
  · have : IsIso ((inclusionData X S).stalkMap x) := stalkMap_inclusionData_isIso X S x
    exact isLocalHom_of_isIso _

private lemma isIso_subsetToHull (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (subsetToHull X S) := by
  have hcomp : ((hullIdeal X S).subschemeι.base ∘ subsetToHull X S) = Subtype.val := rfl
  have hind : Topology.IsInducing (subsetToHull X S) := by
    apply Topology.IsInducing.of_comp (subsetToHull X S).hom.continuous
      (hullIdeal X S).subschemeι.base.hom.continuous
    rw [hcomp]
    exact Topology.IsInducing.subtypeVal
  have hinj : Function.Injective (subsetToHull X S) := by
    intro a b hab
    ext
    exact congrArg (fun z => (hullIdeal X S).subschemeι z) hab
  have hsurj : Function.Surjective (subsetToHull X S) := by
    intro y
    have hy : (hullIdeal X S).subschemeι y ∈ S := by
      have hy' : (hullIdeal X S).subschemeι y ∈ ((hullIdeal X S).support : Set X) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨y, rfl⟩
      change _ ∈ ((Scheme.IdealSheafData.vanishingIdeal ⟨closure S, isClosed_closure⟩).support :
        Set X) at hy'
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hy'
      change (hullIdeal X S).subschemeι y ∈ closure S at hy'
      rwa [hS.closure_eq] at hy'
    refine ⟨⟨_, hy⟩, ?_⟩
    exact (hullIdeal X S).subschemeι.isClosedEmbedding.injective rfl
  let emb : Topology.IsEmbedding (subsetToHull X S) := ⟨hind, hinj⟩
  let e : TopCat.of S ≃ₜ (hull X S).toLocallyRingedSpace.toTopCat :=
    emb.toHomeomorphOfSurjective hsurj
  have he : (TopCat.isoOfHomeo e).hom = subsetToHull X S := by
    ext x
    exact (hullIdeal X S).subschemeι.isClosedEmbedding.injective rfl
  rw [← he]
  exact (TopCat.isoOfHomeo e).isIso_hom

private lemma isIso_inclusionData_c (X : Scheme) (S : Set X) (hS : IsClosed S) :
    IsIso (inclusionData X S).c := by
  have : IsIso (subsetToHull X S) := isIso_subsetToHull X S hS
  let f := subsetToHull X S
  let Fsh : TopCat.Sheaf CommRingCat (hull X S).toTopCat :=
    (hull X S).toSheafedSpace.sheaf
  let Gsh : TopCat.Sheaf CommRingCat (hull X S).toTopCat :=
    (TopCat.Sheaf.pushforward CommRingCat f).obj (subspaceRinged X S).sheaf
  let φ : Fsh ⟶ Gsh := ⟨(inclusionData X S).c⟩
  have hφ_stalk : ∀ y : (hull X S).toTopCat,
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat y).map φ.hom) := by
    intro y
    let x : TopCat.of S := (inv f) y
    have hy : f x = y := by
      simp [x]
    rw [← hy]
    have h1 : IsIso ((inclusionData X S).stalkMap x) := stalkMap_inclusionData_isIso X S x
    have h2 : IsIso ((subspaceRinged X S).presheaf.stalkPushforward CommRingCat f x) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing CommRingCat
        (TopCat.homeoOfIso (asIso f)).isInducing _ x
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 h1
  have : IsIso φ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φ
  exact (TopCat.Sheaf.forget CommRingCat _).map_isIso φ

private lemma isIso_inclusion (X : Scheme) (S : Set X) (h : Locality X S) (hS : IsClosed S) :
    IsIso h.inclusion := by
  have hbase : IsIso (inclusionData X S).base := isIso_subsetToHull X S hS
  have hc : IsIso (inclusionData X S).c := isIso_inclusionData_c X S hS
  have hpre : IsIso (SheafedSpace.forgetToPresheafedSpace.map
      (LocallyRingedSpace.forgetToSheafedSpace.map h.inclusion)) :=
    PresheafedSpace.isIso_of_components (inclusionData X S)
  have hsh : IsIso (LocallyRingedSpace.forgetToSheafedSpace.map h.inclusion) :=
    isIso_of_fully_faithful SheafedSpace.forgetToPresheafedSpace
      (LocallyRingedSpace.forgetToSheafedSpace.map h.inclusion)
  exact isIso_of_reflects_iso h.inclusion LocallyRingedSpace.forgetToSheafedSpace

private lemma overEquiv {B X Y : Scheme} (p : X ⟶ B) (q : Y ⟶ B)
    (S : Set X) (T : Set Y) (hS : IsClosed S) (hT : IsClosed T) :
    Nonempty (((locality_all X S).over p ⟶ (locality_all Y T).over q) ≃
      (hullOver p S ⟶ hullOver q T)) := by
  let F := Scheme.forgetToLocallyRingedSpace
  have hX : IsIso (locality_all X S).inclusion := isIso_inclusion X S (locality_all X S) hS
  have hY : IsIso (locality_all Y T).inclusion := isIso_inclusion Y T (locality_all Y T) hT
  let eX : (locality_all X S).over p ≅ Over.mk (F.map (hullOver p S).hom) :=
    Over.isoMk (@asIso _ _ _ _ (locality_all X S).inclusion hX) rfl
  let eY : (locality_all Y T).over q ≅ Over.mk (F.map (hullOver q T).hom) :=
    Over.isoMk (@asIso _ _ _ _ (locality_all Y T).inclusion hY) rfl
  let e1 : ((locality_all X S).over p ⟶ (locality_all Y T).over q) ≃
      (Over.mk (F.map (hullOver p S).hom) ⟶ Over.mk (F.map (hullOver q T).hom)) :=
    Iso.homCongr eX eY
  let e2 : (hullOver p S ⟶ hullOver q T) ≃
      (Over.mk (F.map (hullOver p S).hom) ⟶ Over.mk (F.map (hullOver q T).hom)) :=
    { toFun := fun g => Over.homMk (F.map g.left) (by
        dsimp
        rw [← F.map_comp, Over.w g])
      invFun := fun g => Over.homMk (F.preimage g.left) (by
        apply F.map_injective
        rw [F.map_comp, F.map_preimage]
        exact Over.w g)
      left_inv := fun g => by
        apply Over.OverMorphism.ext
        exact F.preimage_map g.left
      right_inv := fun g => by
        apply Over.OverMorphism.ext
        exact F.map_preimage g.left }
  exact ⟨e1.trans e2.symm⟩

end OMA.S_mo_268135.Solution

theorem OMA.solution : type_of% @OMA.S_mo_268135.main := by
  refine ⟨OMA.S_mo_268135.Solution.locality_all, ?_, ?_⟩
  · intro X S hS
    exact OMA.S_mo_268135.Solution.isIso_inclusion X S _ hS
  · intro B X Y p q S T hS hT
    exact OMA.S_mo_268135.Solution.overEquiv p q S T hS hT
