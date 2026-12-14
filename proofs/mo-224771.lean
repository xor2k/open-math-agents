import OMAStatements.S_mo_224771
open CategoryTheory Opposite AlgebraicGeometry Topology TopologicalSpace TopCat
open OMA.S_mo_224771
namespace Aux
noncomputable section
open Set Filter
open scoped Topology
variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {f : E → B}

lemma cover (sur : Function.Surjective f) (cl : IsClosedMap f) (sep : IsSeparatedMap f)
    (fin : ∀ b, (f ⁻¹' {b}).Finite) (loc : IsLocalHomeomorph f) : IsCoveringMap f := by
  classical
  intro b
  let S := f ⁻¹' {b}
  have d : S.PairwiseDisjoint 𝓝 := by
    intro x hx y hy ne
    obtain ⟨u,v,hu,hv,xu,yv,h⟩ := sep x y ((show f x = b from hx).trans
      (show f y = b from hy).symm) ne
    exact Filter.disjoint_iff.mpr ⟨u,hu.mem_nhds xu,v,hv.mem_nhds yv,h⟩
  obtain ⟨A,hA,hD⟩ := d.exists_mem_filter_basis (fin b) nhds_basis_opens
  choose D oD mD iD using loc.isLocallyInjective
  let U : S → Set E := fun i => A i ∩ D i
  have oU (i : S) : IsOpen (U i) := (hA i).2.inter (oD i)
  have mU (i : S) : i.val ∈ U i := ⟨(hA i).1,mD i⟩
  have : Finite S := fin b
  obtain ⟨a,ha⟩ := sur b
  have : Nonempty S := ⟨⟨a,ha⟩⟩
  have : Nonempty (B → E) := ⟨fun _ => a⟩
  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  let V := (f '' (⋃ i, U i)ᶜ)ᶜ ∩ ⋂ i, f '' U i
  have oV : IsOpen V := (cl _ (isOpen_iUnion oU).isClosed_compl).isOpen_compl.inter
    (isOpen_iInter_of_finite fun i => loc.isOpenMap _ (oU i))
  have bv : b ∈ V := by
    refine ⟨?_, mem_iInter.mpr fun i => ⟨i,mU i,i.property⟩⟩
    rintro ⟨x,hx,he⟩
    exact hx (mem_iUnion.mpr ⟨⟨x,he⟩,mU ⟨x,he⟩⟩)
  have onto (i : S) : SurjOn f (U i) V := fun _ h => mem_iInter.mp h.2 i
  let tr := IsOpen.trivializationDiscrete (f := f) U V oV
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    (IsEvenlyCovered.of_trivialization (t := tr ?_ ?_ onto ?_ ?_) bv)
  · intro i W hw
    refine ⟨fun h => (h.preimage loc.continuous).inter (oU i),fun h => ?_⟩
    have eq : f '' (f ⁻¹' W ∩ U i) = W := by
      refine Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.1) ?_
      intro y hy
      obtain ⟨x,hx,rfl⟩ := onto i (hw hy)
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    exact eq ▸ loc.isOpenMap _ h
  · exact fun i => (iD i).mono inter_subset_right
  · exact fun i j ne => (hD i.property j.property (fun e => ne (Subtype.ext e))).mono
      inter_subset_left inter_subset_left
  · exact fun x hx => Classical.byContradiction fun hn => hx.1 ⟨x,hn,rfl⟩

lemma proper (hc : IsCoveringMap f) (fin : ∀ b, (f ⁻¹' {b}).Finite) : IsProperMap f := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hc.isLocalHomeomorph.continuous, ?_, fun b => (fin b).isCompact⟩
  intro C hC
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro b hb
  obtain ⟨_,U,bu,ou,_,H,hH⟩ := hc b
  have : Finite (f ⁻¹' {b}) := fin b
  let W : Set U := {x | ∀ i, (H.symm (x,i)).val ∈ Cᶜ}
  have ow : IsOpen W := by
    change IsOpen {x : U | ∀ i, (H.symm (x,i)).val ∈ Cᶜ}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => hC.isOpen_compl.preimage
      (continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have eq (x : U) (i) : f (H.symm (x,i)) = x := by
    rw [← hH, H.apply_symm_apply]
  refine mem_of_superset ((ou.isOpenMap_subtype_val W ow).mem_nhds
    (show b ∈ Subtype.val '' W from ⟨⟨b,bu⟩,fun i h => hb ⟨_,h,eq _ i⟩,rfl⟩)) ?_
  rintro _ ⟨x,hx,rfl⟩ ⟨a,ha,he⟩
  let z : f ⁻¹' U := ⟨a,show f a ∈ U from he.symm ▸ x.property⟩
  have e : (H z).1 = x := Subtype.ext ((hH z).trans he)
  have hn := hx (H z).2
  rw [← e, Prod.mk.eta, H.symm_apply_apply] at hn
  exact hn ha

abbrev R := CommRingCat.{0}
variable {T X : TopCat.{0}} (f : T ⟶ X)

def adj := (Presheaf.pullbackPushforwardAdjunction R f).comp
  (sheafificationAdjunction (Opens.grothendieckTopology T) R)

abbrev pull (F : X.Presheaf R) := (Presheaf.pullback R f ⋙
  presheafToSheaf (Opens.grothendieckTopology T) R).obj F

def sm {F : X.Presheaf R} {G : T.Presheaf R}
    (c : F ⟶ (Presheaf.pushforward R f).obj G) (t : T) :
    F.stalk (f t) ⟶ G.stalk t :=
  (Presheaf.stalkFunctor R (f t)).map c ≫ G.stalkPushforward R f t

lemma sm_comp {F : X.Presheaf R} {G H : T.Presheaf R}
    (c : F ⟶ (Presheaf.pushforward R f).obj G) (d : G ⟶ H) (t : T) :
    sm f (G := H) (c ≫ (Presheaf.pushforward R f).map d) t =
    sm f (G := G) c t ≫ (Presheaf.stalkFunctor R t).map d := by
  apply Presheaf.stalk_hom_ext
  intro U hu
  unfold sm
  erw [Category.assoc, Presheaf.stalkFunctor_map_germ_assoc, Category.assoc,
    Presheaf.stalkPushforward_germ, Presheaf.stalkFunctor_map_germ_assoc, Presheaf.stalkPushforward_germ_assoc,
    Presheaf.stalkFunctor_map_germ]
  rfl

lemma isoComp {A B C : R} (a : A ⟶ B) (b : B ⟶ C) [IsIso a] [IsIso b] :
    IsIso (a ≫ b) := by infer_instance

lemma unit_iso (F : X.Presheaf R) (t : T) :
    IsIso (sm f (G := (pull f F).obj) ((adj f).unit.app F) t) := by
  let P := (Presheaf.pullback R f).obj F
  let u := toSheafify (Opens.grothendieckTopology T) P
  change IsIso (sm f (G := (pull f F).obj)
    ((Presheaf.pullbackPushforwardAdjunction R f).unit.app F ≫
      (Presheaf.pushforward R f).map u) t)
  rw [sm_comp]
  have : IsIso ((Presheaf.stalkFunctor R t).map u) :=
    Presheaf.stalkFunctor_map_unit_toSheafify_isIso t R P
  change IsIso ((Presheaf.stalkPullbackIso R f F t).hom ≫ (Presheaf.stalkFunctor R t).map u)
  exact @isoComp _ _ _ (Presheaf.stalkPullbackIso R f F t).hom ((Presheaf.stalkFunctor R t).map u) inferInstance this


lemma cancelIso {A B C : R} (a : A ⟶ B) (b : B ⟶ C)
    (ha : IsIso a) (hc : IsIso (a ≫ b)) : IsIso b := by
  have h := isoComp (inv a) (a ≫ b)
  rwa [IsIso.inv_hom_id_assoc] at h

lemma universal {F : X.Presheaf R} (G H : T.Sheaf R)
    (c : F ⟶ (Presheaf.pushforward R f).obj G.obj)
    (hc : ∀ t, IsIso (sm f (G := G.obj) c t))
    (p : F ⟶ (Presheaf.pushforward R f).obj H.obj) :
    ∃! d : G.obj ⟶ H.obj, c ≫ (Presheaf.pushforward R f).map d = p := by
  let e := (adj f).homEquiv F G
  let a : pull f F ⟶ G := e.symm c
  have eq : (adj f).unit.app F ≫ (Presheaf.pushforward R f).map a.hom = c := by
    exact (Adjunction.homEquiv_unit (adj f) F G a).symm.trans (e.apply_symm_apply c)
  have ia : IsIso a := by
    apply (Presheaf.isIso_iff_stalkFunctor_map_iso a).mpr
    intro t
    refine cancelIso _ _ (unit_iso f F t) ?_
    erw [← sm_comp,eq]
    exact hc t
  let k := (adj f).homEquiv F H
  let b : pull f F ⟶ H := k.symm p
  have iff (d : G ⟶ H) :
      c ≫ (Presheaf.pushforward R f).map d.hom = p ↔ a ≫ d = b := by
    rw [← k.injective.eq_iff]
    have kb : k b = p := k.apply_symm_apply p
    rw [kb, ← eq]
    change _ ↔ (adj f).homEquiv F H (a ≫ d) = p
    erw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    rfl
  refine ⟨(inv a ≫ b).hom, (iff _).mpr (by erw [IsIso.hom_inv_id_assoc]), ?_⟩
  intro d hd
  let D : G ⟶ H := ⟨d⟩
  have he : D = inv a ≫ b := by erw [← (iff D).mp hd, IsIso.inv_hom_id_assoc]
  exact congrArg (fun m : G ⟶ H => m.hom) he


lemma local_of_iso {A B : R} [IsLocalRing A] (a : A ⟶ B) (ha : IsIso a) :
    IsLocalRing B := by
  have : Nontrivial B := (inv a).hom.domain_nontrivial
  exact IsLocalRing.of_surjective' a.hom (ConcreteCategory.bijective_of_isIso a).2

lemma lift (X : LocallyRingedSpace.{0}) (T : TopCat.{0}) (f : T ⟶ X.toTopCat)
    (hf : FiniteTopologicalCover f) :
    ∃ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ X) (e : Y.toTopCat ≅ T),
      FiniteAnalyticCover p ∧ e.hom ≫ f = p.base := by
  let G := pull f X.presheaf
  let Y : LocallyRingedSpace.{0} :=
    ⟨⟨⟨T,G.obj⟩,G.property⟩, fun t => local_of_iso (A := X.presheaf.stalk (f t)) _ (unit_iso f X.presheaf t)⟩
  let p : Y ⟶ X := ⟨⟨f,(adj f).unit.app X.presheaf⟩,fun t =>
    @isLocalHom_of_isIso _ _ _ (unit_iso f X.presheaf t)⟩
  exact ⟨Y,p,Iso.refl T,⟨hf.1,proper hf.2.1 hf.2.2,hf.2.1.isSeparatedMap,
    hf.2.2,hf.2.1.isLocalHomeomorph,unit_iso f X.presheaf⟩,Category.id_comp f⟩


lemma factor {A B C : PresheafedSpace R} (g : A ⟶ B) (q : B ⟶ C)
    (p : A ⟶ C) (eq : g ≫ q = p) (y : A)
    (hq : IsIso (q.stalkMap (g.base y))) (hp : IsIso (p.stalkMap y)) :
    IsIso (g.stalkMap y) := by
  subst p
  rw [PresheafedSpace.stalkMap.comp] at hp
  exact cancelIso _ _ hq hp

lemma ceq {A B : LocallyRingedSpace.{0}} {p q : A ⟶ B} (h : p = q) :
    HEq p.c q.c := by cases h; rfl

set_option maxHeartbeats 800000 in
lemma maps (X Y Z : LocallyRingedSpace.{0}) (p : Y ⟶ X) (q : Z ⟶ X)
    (hp : ∀ y, IsIso (p.stalkMap y)) (hq : ∀ z, IsIso (q.stalkMap z))
    (h : Y.toTopCat ⟶ Z.toTopCat) (he : h ≫ q.base = p.base) :
    ∃! g : Y ⟶ Z, g.base = h ∧ g ≫ q = p := by
  obtain ⟨⟨b,c⟩,l⟩ := p
  change h ≫ q.base = b at he
  subst b
  obtain ⟨d,hd,uniq⟩ := universal q.base Z.sheaf
    ((TopCat.Sheaf.pushforward R h).obj Y.sheaf) q.c hq c
  let g : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace := ⟨h,d⟩
  have eq : g ≫ q.toHom = (⟨h ≫ q.base,c⟩ : Y.toPresheafedSpace ⟶ X.toPresheafedSpace) := by
    exact congrArg (fun m => (⟨h ≫ q.base,m⟩ : Y.toPresheafedSpace ⟶ X.toPresheafedSpace)) hd
  have ig (y : Y) : IsIso (g.stalkMap y) :=
    factor g q.toHom _ eq y (hq (h y)) (hp y)
  let u : Y ⟶ Z := ⟨g,fun y => @isLocalHom_of_isIso _ _ _ (ig y)⟩
  refine ⟨u,⟨rfl,LocallyRingedSpace.Hom.ext rfl (heq_of_eq hd)⟩,?_⟩
  rintro ⟨⟨k,m⟩,lm⟩ ⟨hk,hm⟩
  change k = h at hk
  subst k
  exact LocallyRingedSpace.Hom.ext rfl (heq_of_eq (uniq m (eq_of_heq (ceq hm))))
end
end Aux

theorem OMA.solution : type_of% @OMA.S_mo_224771.main := by
  intro X a ha
  refine ⟨?_, Aux.lift X, ?_⟩
  · rintro Y p ⟨s,pr,sep,fin,loc,_⟩
    exact ⟨s,Aux.cover s pr.isClosedMap sep fin loc,fin⟩
  · intro Y Z p q hp hq h he
    exact Aux.maps X Y Z p q hp.2.2.2.2.2 hq.2.2.2.2.2 h he
