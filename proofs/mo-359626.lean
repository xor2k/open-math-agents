import OMAStatements.S_mo_359626
import Mathlib

/-!
Rigidity supplies tensor adjunctions on both sides. They let the forgetful functor
create finite limits and colimits by transporting the half-braidings of the diagram.
Normality then descends from the underlying abelian category, as in the
MathOverflow discussion of problem 359626.
-/

namespace OMA.P_mo_359626

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]

/-- helper for (L): tensoring on either side with a fixed object preserves limits
(it is a right adjoint by rigidity). -/
lemma preservesLimits_tensorLeft (U : C) : PreservesLimits (tensorLeft U) :=
  (tensorLeftAdjunction U (Uᘁ)).rightAdjoint_preservesLimits

lemma preservesLimits_tensorRight (U : C) : PreservesLimits (tensorRight U) :=
  (tensorRightAdjunction (ᘁU) U).rightAdjoint_preservesLimits

/-- helper for (C): tensoring with a fixed object preserves colimits (left adjoint). -/
lemma preservesColimits_tensorLeft (U : C) : PreservesColimits (tensorLeft U) :=
  (tensorLeftAdjunction (ᘁU) U).leftAdjoint_preservesColimits

lemma preservesColimits_tensorRight (U : C) : PreservesColimits (tensorRight U) :=
  (tensorRightAdjunction U (Uᘁ)).leftAdjoint_preservesColimits

noncomputable def createsFiniteLimits_forget : CreatesFiniteLimits (Center.forget C) := by
  constructor
  intro J _ _
  constructor
  intro K
  apply createsLimitOfReflectsIso
  intro c hc
  haveI := preservesLimits_tensorLeft (C := C)
  haveI := preservesLimits_tensorRight (C := C)
  let L (U : C) := isLimitOfPreserves (tensorLeft U) hc
  let R (U : C) := isLimitOfPreserves (tensorRight U) hc
  let e (U : C) :
      (K ⋙ Center.forget C) ⋙ tensorRight U ≅ (K ⋙ Center.forget C) ⋙ tensorLeft U :=
    NatIso.ofComponents (fun j => (K.obj j).2.β U) (fun f => (K.map f).comm U)
  let β (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt := (R U).conePointsIsoOfNatIso (L U) (e U)
  have hβ (U : C) (j : J) :
      (β U).hom ≫ (U ◁ c.π.app j) = (c.π.app j ▷ U) ≫ ((K.obj j).2.β U).hom :=
    (R U).conePointsIsoOfNatIso_hom_comp (L U) (e U) j
  let Z : Center C := ⟨c.pt, {
    β := β
    naturality := fun {U V} f => by
      apply (L V).hom_ext
      intro j
      change ((c.pt ◁ f) ≫ (β V).hom) ≫ (V ◁ c.π.app j) =
        ((β U).hom ≫ f ▷ c.pt) ≫ (V ◁ c.π.app j)
      erw [Category.assoc, Category.assoc, hβ V j, whisker_exchange_assoc (c.π.app j) f,
        ← whisker_exchange f (c.π.app j),
        ← Category.assoc (β U).hom (U ◁ c.π.app j), hβ U j, Category.assoc]
      exact congrArg (fun g => (c.π.app j ▷ U) ≫ g) ((K.obj j).2.naturality f)
    monoidal := fun U V => by
      apply (L (U ⊗ V)).hom_ext
      intro j
      let p : c.pt ⟶ (K.obj j).1 := c.π.app j
      change (β (U ⊗ V)).hom ≫ ((U ⊗ V) ◁ p) =
        ((α_ _ _ _).inv ≫ (β U).hom ▷ V ≫ (α_ _ _ _).hom ≫
          U ◁ (β V).hom ≫ (α_ _ _ _).inv) ≫ ((U ⊗ V) ◁ p)
      simp only [Category.assoc]
      erw [hβ (U ⊗ V) j, (K.obj j).2.monoidal,
        ← associator_inv_naturality_right U V p,
        ← whiskerLeft_comp_assoc U (β V).hom (V ◁ p), hβ V j, whiskerLeft_comp_assoc,
        ← associator_naturality_middle_assoc U p V,
        ← comp_whiskerRight_assoc, hβ U j, comp_whiskerRight_assoc,
        ← associator_inv_naturality_left_assoc p U V]
      rfl
  }⟩
  let d : Cone K := {
    pt := Z
    π := {
      app := fun j => ⟨c.π.app j, fun U => (hβ U j).symm⟩
      naturality := fun i j f => Center.ext _ _ (by
        change 𝟙 _ ≫ c.π.app j = c.π.app i ≫ (K.map f).f
        erw [Category.id_comp]
        exact (c.w f).symm)
    }
  }
  refine ⟨⟨d, Cone.ext (Iso.refl _) (fun j => (Category.id_comp (c.π.app j)).symm)⟩, ?_⟩
  have liftComm (s : Cone K) (U : C) :
      (hc.lift ((Center.forget C).mapCone s) ▷ U) ≫ (β U).hom =
        (s.pt.2.β U).hom ≫ (U ◁ hc.lift ((Center.forget C).mapCone s)) := by
    apply (L U).hom_ext
    intro j
    let g : s.pt.1 ⟶ c.pt := hc.lift ((Center.forget C).mapCone s)
    have hg : g ≫ c.π.app j = (s.π.app j).f := hc.fac ((Center.forget C).mapCone s) j
    change ((g ▷ U) ≫ (β U).hom) ≫ (U ◁ c.π.app j) =
      ((s.pt.2.β U).hom ≫ (U ◁ g)) ≫ (U ◁ c.π.app j)
    erw [Category.assoc, Category.assoc, hβ U j, ← comp_whiskerRight_assoc,
      ← whiskerLeft_comp, hg]
    exact (s.π.app j).comm U
  refine {
    lift := fun s => ⟨hc.lift ((Center.forget C).mapCone s), liftComm s⟩
    fac := fun s j => Center.ext _ _ (hc.fac ((Center.forget C).mapCone s) j)
    uniq := fun s f h => Center.ext _ _ (hc.uniq ((Center.forget C).mapCone s) f.f
      (fun j => congrArg Center.Hom.f (h j)))
  }

noncomputable def createsFiniteColimits_forget : CreatesFiniteColimits (Center.forget C) := by
  constructor
  intro J _ _
  constructor
  intro K
  apply createsColimitOfReflectsIso
  intro c hc
  haveI := preservesColimits_tensorLeft (C := C)
  haveI := preservesColimits_tensorRight (C := C)
  let L (U : C) := isColimitOfPreserves (tensorLeft U) hc
  let R (U : C) := isColimitOfPreserves (tensorRight U) hc
  let e (U : C) :
      (K ⋙ Center.forget C) ⋙ tensorRight U ≅ (K ⋙ Center.forget C) ⋙ tensorLeft U :=
    NatIso.ofComponents (fun j => (K.obj j).2.β U) (fun f => (K.map f).comm U)
  let β (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt := (R U).coconePointsIsoOfNatIso (L U) (e U)
  have hβ (U : C) (j : J) :
      (c.ι.app j ▷ U) ≫ (β U).hom = ((K.obj j).2.β U).hom ≫ (U ◁ c.ι.app j) :=
    (R U).comp_coconePointsIsoOfNatIso_hom (L U) (e U) j
  have hβa (U : C) (j : J) {X : C} (f : U ⊗ c.pt ⟶ X) :
      (c.ι.app j ▷ U) ≫ (β U).hom ≫ f =
        ((K.obj j).2.β U).hom ≫ (U ◁ c.ι.app j) ≫ f := (Category.assoc _ _ _).symm.trans
          ((congrArg (fun g => g ≫ f) (hβ U j)).trans (Category.assoc _ _ _))
  let Z : Center C := ⟨c.pt, {
    β := β
    naturality := fun {U V} f => by
      apply (R U).hom_ext
      intro j
      change (c.ι.app j ▷ U) ≫ (c.pt ◁ f) ≫ (β V).hom =
        (c.ι.app j ▷ U) ≫ (β U).hom ≫ f ▷ c.pt
      erw [← whisker_exchange_assoc (c.ι.app j) f, hβ V j, hβa U j,
        whisker_exchange f (c.ι.app j)]
      exact (HalfBraiding.naturality_assoc (K.obj j).2 f _)
    monoidal := fun U V => by
      apply (R (U ⊗ V)).hom_ext
      intro j
      let p : (K.obj j).1 ⟶ c.pt := c.ι.app j
      change (p ▷ (U ⊗ V)) ≫ (β (U ⊗ V)).hom =
        (p ▷ (U ⊗ V)) ≫ (α_ _ _ _).inv ≫ (β U).hom ▷ V ≫
          (α_ _ _ _).hom ≫ U ◁ (β V).hom ≫ (α_ _ _ _).inv
      erw [hβ (U ⊗ V) j, (K.obj j).2.monoidal,
        associator_inv_naturality_left_assoc p U V, ← comp_whiskerRight_assoc,
        hβ U j, comp_whiskerRight_assoc, associator_naturality_middle_assoc U p V,
        ← whiskerLeft_comp_assoc, hβ V j, whiskerLeft_comp_assoc,
        associator_inv_naturality_right U V p]
      simp only [Category.assoc] <;> rfl
  }⟩
  let d : Cocone K := {
    pt := Z
    ι := {
      app := fun j => ⟨c.ι.app j, fun U => hβ U j⟩
      naturality := fun i j f => Center.ext _ _ (by
        change (K.map f).f ≫ c.ι.app j = c.ι.app i ≫ 𝟙 _
        erw [Category.comp_id]
        exact c.w f)
    }
  }
  refine ⟨⟨d, Cocone.ext (Iso.refl _) (fun j => Category.comp_id (c.ι.app j))⟩, ?_⟩
  have descComm (s : Cocone K) (U : C) :
      (hc.desc ((Center.forget C).mapCocone s) ▷ U) ≫ (s.pt.2.β U).hom =
        (β U).hom ≫ (U ◁ hc.desc ((Center.forget C).mapCocone s)) := by
    apply (R U).hom_ext
    intro j
    let g : c.pt ⟶ s.pt.1 := hc.desc ((Center.forget C).mapCocone s)
    have hg : c.ι.app j ≫ g = (s.ι.app j).f := hc.fac ((Center.forget C).mapCocone s) j
    change (c.ι.app j ▷ U) ≫ (g ▷ U) ≫ (s.pt.2.β U).hom =
      (c.ι.app j ▷ U) ≫ (β U).hom ≫ (U ◁ g)
    erw [hβa U j, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, hg]
    exact (s.ι.app j).comm U
  refine {
    desc := fun s => ⟨hc.desc ((Center.forget C).mapCocone s), descComm s⟩
    fac := fun s j => Center.ext _ _ (hc.fac ((Center.forget C).mapCocone s) j)
    uniq := fun s f h => Center.ext _ _ (hc.uniq ((Center.forget C).mapCocone s) f.f
      (fun j => congrArg Center.Hom.f (h j)))
  }

lemma hasFiniteLimits_center : HasFiniteLimits (Center C) := by
  letI := createsFiniteLimits_forget (C := C)
  exact hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (Center.forget C)

lemma hasFiniteColimits_center : HasFiniteColimits (Center C) := by
  letI := createsFiniteColimits_forget (C := C)
  exact hasFiniteColimits_of_hasColimits_of_createsFiniteColimits (Center.forget C)

lemma hasZeroObject_center : HasZeroObject (Center C) := by
  haveI := hasFiniteLimits_center (C := C)
  haveI := hasFiniteColimits_center (C := C)
  letI := createsFiniteLimits_forget (C := C)
  letI := createsFiniteColimits_forget (C := C)
  have hI : IsZero ((Center.forget C).obj (⊥_ (Center C))) :=
    (IsInitial.isInitialObj (Center.forget C) _ initialIsInitial).isZero
  have hT : IsZero ((Center.forget C).obj (⊤_ (Center C))) :=
    (IsTerminal.isTerminalObj (Center.forget C) _ terminalIsTerminal).isZero
  let t : ⊥_ (Center C) ⟶ ⊤_ (Center C) := initial.to _
  haveI : IsIso t.f := ⟨⟨hT.to_ _, hI.eq_of_src _ _, hT.eq_of_src _ _⟩⟩
  haveI : IsIso t := Center.isIso_of_f_isIso t
  have hZ : IsZero (⊥_ (Center C)) := by
    refine ⟨fun Y => ⟨⟨⟨initial.to Y⟩, fun f => initial.hom_ext _ _⟩⟩, fun Y => ?_⟩
    refine ⟨⟨⟨terminal.from Y ≫ inv t⟩, fun f => ?_⟩⟩
    rw [← cancel_mono t]
    exact terminal.hom_ext _ _
  exact hZ.hasZeroObject

/-- (N): monomorphisms in the center are normal (proved from (L) and (C)). -/
noncomputable def normalMono [HasZeroObject (Center C)] [HasZeroMorphisms (Center C)]
    {X Y : Center C} (f : X ⟶ Y) [Mono f] : NormalMono f := by
  letI := createsFiniteLimits_forget (C := C)
  letI := createsFiniteColimits_forget (C := C)
  haveI := hasFiniteLimits_center (C := C)
  haveI := hasFiniteColimits_center (C := C)
  haveI : Mono ((Center.forget C).map f) := (Center.forget C).map_mono f
  have hs : IsColimit (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) :=
    cokernelIsCokernel f
  have hs' := isColimitCoforkMapOfIsColimit' (Center.forget C) (cokernel.condition f) hs
  have hk := Abelian.monoIsKernelOfCokernel _ hs'
  have hk' : IsLimit (KernelFork.ofι f (cokernel.condition f)) :=
    isLimitOfReflects (Center.forget C)
      ((isLimitMapConeForkEquiv' (Center.forget C) (cokernel.condition f)).symm hk)
  exact ⟨_, cokernel.π f, cokernel.condition f, hk'⟩

/-- (N, dual): epimorphisms in the center are normal (proved from (L) and (C)). -/
noncomputable def normalEpi [HasZeroObject (Center C)] [HasZeroMorphisms (Center C)]
    {X Y : Center C} (f : X ⟶ Y) [Epi f] : NormalEpi f := by
  letI := createsFiniteLimits_forget (C := C)
  letI := createsFiniteColimits_forget (C := C)
  haveI := hasFiniteLimits_center (C := C)
  haveI := hasFiniteColimits_center (C := C)
  haveI : Epi ((Center.forget C).map f) := (Center.forget C).map_epi f
  have hs : IsLimit (KernelFork.ofι (kernel.ι f) (kernel.condition f)) :=
    kernelIsKernel f
  have hs' := isLimitForkMapOfIsLimit' (Center.forget C) (kernel.condition f) hs
  have hk := Abelian.epiIsCokernelOfKernel _ hs'
  have hk' : IsColimit (CokernelCofork.ofπ f (kernel.condition f)) :=
    isColimitOfReflects (Center.forget C)
      ((isColimitMapCoconeCoforkEquiv' (Center.forget C) (kernel.condition f)).symm hk)
  exact ⟨_, kernel.ι f, kernel.condition f, hk'⟩

end OMA.P_mo_359626

open OMA.P_mo_359626 CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_359626.main := by
  intro C _ _ _ _
  haveI := hasFiniteLimits_center (C := C)
  haveI := hasFiniteColimits_center (C := C)
  haveI := hasZeroObject_center (C := C)
  letI : HasZeroMorphisms (Center C) := HasZeroObject.zeroMorphismsOfZeroObject
  letI : NonPreadditiveAbelian (Center C) :=
    { normalMonoOfMono := fun f _ => ⟨normalMono f⟩
      normalEpiOfEpi := fun f _ => ⟨normalEpi f⟩ }
  exact ⟨NonPreadditiveAbelian.abelian (Center C)⟩
