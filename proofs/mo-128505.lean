import OMAStatements.S_mo_128505
import Mathlib

namespace OMA.P_mo_128505

open CategoryTheory CategoryTheory.Limits OMA.S_mo_128505

private def famToOver (P : Type u) : (Discrete P ⥤ Type u) ⥤ Over P where
  obj F := Over.mk (TypeCat.ofHom fun z : Σ p : P, F.obj ⟨p⟩ => z.1)
  map η := Over.homMk (TypeCat.ofHom fun z => ⟨z.1, η.app ⟨z.1⟩ z.2⟩) (by ext z; rfl)
  map_id F := by
    apply Over.OverMorphism.ext; ext z
    cases z; rfl
  map_comp η θ := by
    apply Over.OverMorphism.ext; ext z
    cases z; rfl

private def overToFam (P : Type u) : Over P ⥤ (Discrete P ⥤ Type u) where
  obj Y := Discrete.functor fun p : P => { y : Y.left // Y.hom y = p }
  map f := Discrete.natTrans fun p => TypeCat.ofHom fun y =>
    ⟨f.left y.1, by
      have hw := congrArg (fun φ => φ y.1) f.w
      exact hw.trans y.2⟩
  map_id Y := by
    ext p y; cases p; apply Subtype.ext; rfl
  map_comp f g := by
    ext p y; cases p; apply Subtype.ext; rfl

private def famEquivOver (P : Type u) : (Discrete P ⥤ Type u) ≌ Over P where
  functor := famToOver P
  inverse := overToFam P
  unitIso := NatIso.ofComponents (fun F => NatIso.ofComponents (fun p =>
    Equiv.toIso
      { toFun := fun x => ⟨⟨p.as, x⟩, rfl⟩
        invFun := fun z =>
          cast (congrArg (fun q => F.obj ⟨q⟩) z.2) z.1.2
        left_inv := fun _ => rfl
        right_inv := fun z => by
          obtain ⟨⟨q, x⟩, hq⟩ := z
          cases p with | mk p =>
            dsimp only at hq
            subst hq
            rfl }) (by
    intro p q f
    cases p with | mk p =>
    cases q with | mk q =>
    have hpq : p = q := Discrete.eq_of_hom f
    subst hpq
    have hf : f = 𝟙 (Discrete.mk p) := Subsingleton.elim _ _
    subst hf
    simp)) (by
    intro F G η
    ext p x; cases p; apply Subtype.ext; rfl)
  counitIso := NatIso.ofComponents (fun Y => Over.isoMk
    (Equiv.toIso
      { toFun := fun z => z.2.1
        invFun := fun y => ⟨Y.hom y, ⟨y, rfl⟩⟩
        left_inv := fun z => by
          obtain ⟨p, ⟨y, hy⟩⟩ := z
          dsimp only at hy
          subst hy
          rfl
        right_inv := fun _ => rfl }) (by
    ext z; exact z.2.2)) (by
    intro Y Z f
    apply Over.OverMorphism.ext; ext z
    cases z; rfl)
  functor_unitIso_comp F := by
    apply Over.OverMorphism.ext; ext z
    cases z; rfl

private noncomputable def evalToFam {C : Type (u + 1)} [Category.{u} C] {P : Type u}
    (pt : P → (C ⥤ Type u)) : C ⥤ (Discrete P ⥤ Type u) where
  obj X := Discrete.functor fun p : P => (pt p).obj X
  map f := Discrete.natTrans fun p => (pt p.as).map f
  map_id X := by ext p x; cases p; simp
  map_comp f g := by ext p x; cases p; simp

private noncomputable def evalToFamCompIso {C : Type (u + 1)} [Category.{u} C] {P : Type u}
    (pt : P → (C ⥤ Type u)) : evalToFam pt ⋙ famToOver P ≅ evalToOver pt :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f; apply Over.OverMorphism.ext; ext z; cases z; simp [evalToFam, famToOver, evalToOver])

private noncomputable def evalToFamRight {C : Type (u + 1)} [Category.{u} C] [HasLimitsOfSize.{u, u} C]
    {P : Type u} (R : P → (Type u ⥤ C)) : (Discrete P ⥤ Type u) ⥤ C where
  obj F := ∏ᶜ fun p : P => (R p).obj (F.obj ⟨p⟩)
  map η := Pi.lift fun p : P => Pi.π _ p ≫ (R p).map (η.app ⟨p⟩)
  map_id F := by
    apply limit.hom_ext; intro j; cases j with | mk p =>
      simp
  map_comp η θ := by
    apply limit.hom_ext; intro j; cases j with | mk p =>
      simp

private noncomputable def evalToFamAdj {C : Type (u + 1)} [Category.{u} C] [HasLimitsOfSize.{u, u} C]
    {P : Type u} (pt : P → (C ⥤ Type u)) (R : P → (Type u ⥤ C))
    (adjP : ∀ p : P, pt p ⊣ R p) : evalToFam pt ⊣ evalToFamRight R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X F =>
        { toFun := fun η => Pi.lift fun p : P => (adjP p).homEquiv X (F.obj ⟨p⟩) (η.app ⟨p⟩)
          invFun := fun g => Discrete.natTrans fun p =>
            ((adjP p.as).homEquiv X (F.obj p)).symm (g ≫ Pi.π _ p.as)
          left_inv := fun η => by
            apply NatTrans.ext; funext p; cases p with | mk p =>
              change ((adjP p).homEquiv X (F.obj ⟨p⟩)).symm
                ((Pi.lift fun q : P => (adjP q).homEquiv X (F.obj ⟨q⟩) (η.app ⟨q⟩)) ≫ Pi.π _ p) = η.app ⟨p⟩
              rw [Pi.lift_π]
              exact ((adjP p).homEquiv X (F.obj ⟨p⟩)).left_inv (η.app ⟨p⟩)
          right_inv := fun g => by
            apply limit.hom_ext; intro j; cases j with | mk p =>
              rw [Pi.lift_π]
              exact ((adjP p).homEquiv X (F.obj ⟨p⟩)).right_inv (g ≫ Pi.π _ p) }
      homEquiv_naturality_left_symm := fun {X' X F} f g => by
        apply NatTrans.ext; funext p; cases p with | mk p =>
          dsimp only [evalToFamRight] at g ⊢
          change ((adjP p).homEquiv X' (F.obj ⟨p⟩)).symm ((f ≫ g) ≫ Pi.π (fun q => (R q).obj (F.obj ⟨q⟩)) p) =
            (pt p).map f ≫ ((adjP p).homEquiv X (F.obj ⟨p⟩)).symm (g ≫ Pi.π (fun q => (R q).obj (F.obj ⟨q⟩)) p)
          rw [Category.assoc]
          exact Adjunction.homEquiv_naturality_left_symm (adjP p) f (g ≫ Pi.π (fun q => (R q).obj (F.obj ⟨q⟩)) p)
      homEquiv_naturality_right := fun {X F G} η θ => by
        apply limit.hom_ext; intro j; cases j with | mk p =>
          dsimp only [evalToFamRight, Equiv.coe_fn_mk]
          change (Pi.lift fun q : P => (adjP q).homEquiv X (G.obj ⟨q⟩) ((η ≫ θ).app ⟨q⟩)) ≫
              Pi.π (fun q => (R q).obj (G.obj ⟨q⟩)) p =
            ((Pi.lift fun q : P => (adjP q).homEquiv X (F.obj ⟨q⟩) (η.app ⟨q⟩)) ≫
              Pi.lift fun q : P => Pi.π (fun r => (R r).obj (F.obj ⟨r⟩)) q ≫ (R q).map (θ.app ⟨q⟩)) ≫
              Pi.π (fun q => (R q).obj (G.obj ⟨q⟩)) p
          rw [Pi.lift_π, Category.assoc, Pi.lift_π, ← Category.assoc, Pi.lift_π]
          exact Adjunction.homEquiv_naturality_right (adjP p) (η.app ⟨p⟩) (θ.app ⟨p⟩) }

private lemma preservesFiniteLimits_evalToFam {C : Type (u + 1)} [Category.{u} C] {P : Type u}
    (pt : P → (C ⥤ Type u)) (hpt : ∀ p : P, PreservesFiniteLimits (pt p)) :
    PreservesFiniteLimits (evalToFam pt) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  refine evaluationJointlyReflectsLimits ((evalToFam pt).mapCone c) fun p => ?_
  have := hpt p.as
  exact isLimitOfPreserves (pt p.as) hc

private lemma reflectsIso_evalToFam {C : Type (u + 1)} [Category.{u} C] {P : Type u}
    (pt : P → (C ⥤ Type u))
    (hcons : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (∀ p : P, IsIso ((pt p).map f)) → IsIso f) :
    (evalToFam pt).ReflectsIsomorphisms :=
  ⟨fun f hf => hcons f fun p => by
    haveI : IsIso ((evalToFam pt).map f) := hf
    exact inferInstanceAs (IsIso (((evalToFam pt).map f).app ⟨p⟩))⟩

private lemma part1 {C D : Type u} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (fStar : Sheaf K (Type u) ⥤ Sheaf J (Type u))
    (fPush : Sheaf J (Type u) ⥤ Sheaf K (Type u))
    (adj : fStar ⊣ fPush)
    [PreservesFiniteLimits fStar] [fStar.ReflectsIsomorphisms] :
    PreservesFiniteLimits adj.toComonad.toFunctor ∧
      (Comonad.comparison adj).IsEquivalence ∧
        Nonempty (Comonad.comparison adj ⋙ adj.toComonad.forget ≅ fStar) := by
  haveI : HasLimitsOfSize.{u, u} (Sheaf K (Type u)) := inferInstance
  have : PreservesLimitsOfSize.{u, u} fPush := adj.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} fPush :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} fPush
  have : PreservesFiniteLimits fPush := inferInstance
  have hlex : PreservesFiniteLimits adj.toComonad.toFunctor :=
    comp_preservesFiniteLimits fPush fStar
  have : Comonad.PreservesLimitOfIsCosplitPair fStar :=
    ⟨fun _ _ _ => inferInstance⟩
  have : Comonad.HasEqualizerOfIsCosplitPair fStar :=
    ⟨fun _ _ _ => inferInstance⟩
  let com : ComonadicLeftAdjoint fStar :=
    Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms adj
  haveI : (Comonad.comparison adj).IsEquivalence := com.eqv
  exact ⟨hlex, inferInstance, ⟨Comonad.comparisonForget adj⟩⟩

private lemma part3 {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (P : Type u) (pt : P → (Sheaf J (Type u) ⥤ Type u))
    (R : P → (Type u ⥤ Sheaf J (Type u)))
    (hR : ∀ p : P, Nonempty (pt p ⊣ R p))
    (hfl : ∀ p : P, PreservesFiniteLimits (pt p))
    (hcons : ∀ ⦃X Y : Sheaf J (Type u)⦄ (f : X ⟶ Y), (∀ p : P, IsIso ((pt p).map f)) → IsIso f) :
    ∃ T : Comonad (Over P),
      PreservesFiniteLimits T.toFunctor ∧
        ∃ e : Sheaf J (Type u) ≌ T.Coalgebra,
          Nonempty (e.functor ⋙ T.forget ≅ evalToOver pt) := by
  haveI : HasLimitsOfSize.{u, u} (Sheaf J (Type u)) := inferInstance
  let adjP : ∀ p : P, pt p ⊣ R p := fun p => (hR p).some
  let eqv := famEquivOver P
  let adj₀ : evalToFam pt ⊣ evalToFamRight R := evalToFamAdj pt R adjP
  let adj : Adjunction (evalToOver pt) (eqv.inverse ⋙ evalToFamRight R) :=
    (adj₀.comp eqv.toAdjunction).ofNatIsoLeft (evalToFamCompIso pt)
  haveI : PreservesFiniteLimits (evalToFam pt) := preservesFiniteLimits_evalToFam pt hfl
  haveI : (evalToFam pt).ReflectsIsomorphisms := reflectsIso_evalToFam pt hcons
  have : PreservesLimitsOfSize.{u, u} eqv.functor := eqv.symm.toAdjunction.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} eqv.functor := preservesLimitsOfSize_shrink.{0, u, 0, u} eqv.functor
  have : PreservesFiniteLimits (evalToFam pt ⋙ famToOver P) := comp_preservesFiniteLimits (evalToFam pt) eqv.functor
  haveI : PreservesFiniteLimits (evalToOver pt) :=
    preservesFiniteLimits_of_natIso (evalToFamCompIso pt)
  haveI : (evalToOver pt).ReflectsIsomorphisms := by
    refine ⟨fun {X Y} f hf => ?_⟩
    haveI : IsIso ((evalToFam pt ⋙ famToOver P).map f) := by
      have hnat := (evalToFamCompIso pt).hom.naturality f
      have heq : (evalToFam pt ⋙ famToOver P).map f =
          (evalToFamCompIso pt).hom.app X ≫
          ((evalToOver pt).map f ≫
          (evalToFamCompIso pt).inv.app Y) := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
      rw [heq]
      haveI : IsIso ((evalToOver pt).map f) := hf
      infer_instance
    haveI : IsIso (eqv.functor.map ((evalToFam pt).map f)) := this
    haveI : IsIso ((evalToFam pt).map f) :=
      isIso_of_reflects_iso _ eqv.functor
    exact isIso_of_reflects_iso f (evalToFam pt)
  haveI : PreservesLimitsOfSize.{u, u} (eqv.inverse ⋙ evalToFamRight R) :=
    adj.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} (eqv.inverse ⋙ evalToFamRight R) :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} (eqv.inverse ⋙ evalToFamRight R)
  haveI : PreservesFiniteLimits (eqv.inverse ⋙ evalToFamRight R) := inferInstance
  have hlex : PreservesFiniteLimits adj.toComonad.toFunctor :=
    comp_preservesFiniteLimits _ _
  have : Comonad.PreservesLimitOfIsCosplitPair (evalToOver pt) :=
    ⟨fun _ _ _ => inferInstance⟩
  have : Comonad.HasEqualizerOfIsCosplitPair (evalToOver pt) :=
    ⟨fun _ _ _ => inferInstance⟩
  let com : ComonadicLeftAdjoint (evalToOver pt) :=
    Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms adj
  haveI : (Comonad.comparison adj).IsEquivalence := com.eqv
  exact ⟨adj.toComonad, hlex, (Comonad.comparison adj).asEquivalence,
    ⟨Comonad.comparisonForget adj⟩⟩

end OMA.P_mo_128505

theorem OMA.solution : type_of% @OMA.S_mo_128505.main :=
  ⟨fun J K fStar fPush adj _ _ => OMA.P_mo_128505.part1 J K fStar fPush adj,
   fun P => ⟨OMA.P_mo_128505.famEquivOver P⟩,
   fun J P pt R hR hfl hcons => OMA.P_mo_128505.part3 J P pt R hR hfl hcons⟩
