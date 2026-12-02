import OMAStatements.S_mo_293894

/-!
The algebraic theory of actions of the monoid of endomaps of `Bool` is a counterexample.
Its category of models is equivalent to a functor category into `Type`. The two constant
endomaps of `Bool` give unary operations that fail the interchange law.
-/

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_293894

namespace OMA.Mo293894

private abbrev M := Function.End Bool

/-- A context of variables in the theory of `M`-actions. -/
private structure Theory where
  arity : ℕ

/-- Each output term is a monoid element acting on one input variable. -/
private instance : SmallCategory Theory where
  Hom X Y := Fin Y.arity → Fin X.arity × M
  id _ := fun i => (i, 1)
  comp f g := fun j => ((f (g j).1).1, (g j).2 * (f (g j).1).2)
  id_comp f := by funext j; exact Prod.ext rfl (mul_one _)
  comp_id f := by funext j; exact Prod.ext rfl (one_mul _)
  assoc f g h := by funext j; exact Prod.ext rfl (mul_assoc _ _ _).symm

private abbrev generator : Theory := ⟨1⟩

private def projection {X : Theory} (i : Fin X.arity) : X ⟶ generator :=
  fun _ => (i, 1)

private def unary (a : M) : generator ⟶ generator := fun i => (i, a)

private theorem comp_projection {X Y : Theory} (f : X ⟶ Y) (j : Fin Y.arity) :
    f ≫ projection j = projection (f j).1 ≫ unary (f j).2 := by
  funext k
  rw [Fin.eq_zero k]
  exact Prod.ext rfl ((one_mul _).trans (mul_one _).symm)

private abbrev productFan {J : Type} (A : J → Theory) {X : Theory}
    (e : (Σ j, Fin (A j).arity) ≃ Fin X.arity) : Fan A :=
  Fan.mk X (fun j i => (e ⟨j, i⟩, 1))

private def productFanLimit {J : Type} (A : J → Theory) {X : Theory}
    (e : (Σ j, Fin (A j).arity) ≃ Fin X.arity) : IsLimit (productFan A e) := by
  refine Fan.IsLimit.mk _ (fun s i => Sigma.uncurry s.proj (e.symm i)) ?_ ?_
  · intro s j
    funext i
    change Sigma.uncurry s.proj (e.symm (e ⟨j, i⟩)) = s.proj j i
    rw [e.symm_apply_apply]
    rfl
  · intro s f hf
    funext i
    obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    exact congrFun (hf j) k

private instance : HasFiniteProducts Theory where
  out n := ⟨fun F => by
    classical
    let A : Fin n → Theory := fun j => F.obj ⟨j⟩
    let X : Theory := ⟨Fintype.card (Σ j, Fin (A j).arity)⟩
    let e : (Σ j, Fin (A j).arity) ≃ Fin X.arity := Fintype.equivFin _
    let h : HasLimit (Discrete.functor A) := ⟨⟨productFan A e, productFanLimit A e⟩⟩
    exact hasLimit_of_iso (show Discrete.functor A ≅ F from Discrete.natIso fun _ => Iso.refl _)⟩

private def powerLimit (X : Theory) :
    IsLimit (Fan.mk X (fun i : Fin X.arity => projection i)) :=
  productFanLimit (fun _ => generator) (Equiv.sigmaUnique (Fin X.arity) (fun _ => Fin 1))

private theorem isPower (X : Theory) :
    ∃ n : ℕ, Nonempty (X ≅ ∏ᶜ fun _ : Fin n => generator) :=
  ⟨X.arity, ⟨(powerLimit X).conePointUniqueUpToIso (productIsProduct _)⟩⟩

private abbrev Actions := SingleObj M ⥤ Type

private def unaryInclusion : SingleObj M ⥤ Theory where
  obj _ := generator
  map a := unary a
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Extend an action to contexts by taking powers of its underlying set. -/
private abbrev extend (F : Actions) : Theory ⥤ Type where
  obj X := Fin X.arity → F.obj (SingleObj.star M)
  map f := ↾fun a j => F.map (f j).2 (a (f j).1)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro a
    funext j
    change F.map (𝟙 (SingleObj.star M)) (a j) = a j
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    funext j
    change F.map (SingleObj.toEnd M (f (g j).1).2 ≫ SingleObj.toEnd M (g j).2)
      (a (f (g j).1).1) = _
    rw [F.map_comp]
    rfl

private theorem extend_product_apply {J : Type} (F : Actions) (A : J → Theory)
    {X : Theory} (e : (Σ j, Fin (A j).arity) ≃ Fin X.arity)
    (j : J) (a : (extend F).obj X) (i : Fin (A j).arity) :
    ((extend F).map ((productFan A e).proj j) a) i = a (e ⟨j, i⟩) := by
  change F.map (𝟙 (SingleObj.star M)) (a (e ⟨j, i⟩)) = _
  simp

private def extendProductLimit {J : Type} (F : Actions) (A : J → Theory)
    {X : Theory} (e : (Σ j, Fin (A j).arity) ≃ Fin X.arity) :
    IsLimit ((extend F).mapCone (productFan A e)) where
  lift s := ↾fun a i => Sigma.uncurry (fun j => s.π.app ⟨j⟩ a) (e.symm i)
  fac s j := by
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    change ((extend F).map ((productFan A e).proj j.as)
      (fun k => Sigma.uncurry (fun l => s.π.app ⟨l⟩ a) (e.symm k))) i = s.π.app j a i
    rw [extend_product_apply, e.symm_apply_apply]
    rfl
  uniq s f hf := by
    apply ConcreteCategory.hom_ext
    intro a
    funext i
    obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective i
    have h := congrArg (fun u => u a k) (hf ⟨j⟩)
    change ((extend F).map ((productFan A e).proj j) (f a)) k = s.π.app ⟨j⟩ a k at h
    rw [extend_product_apply] at h
    change f a (e ⟨j, k⟩) =
      Sigma.uncurry (fun l => s.π.app ⟨l⟩ a) (e.symm (e ⟨j, k⟩))
    rwa [e.symm_apply_apply]

private theorem extendPreserves (F : Actions) : PreservesFiniteProducts (extend F) := by
  classical
  refine ⟨fun n => ?_⟩
  have (A : Fin n → Theory) : PreservesLimit (Discrete.functor A) (extend F) := by
    let X : Theory := ⟨Fintype.card (Σ j, Fin (A j).arity)⟩
    let e : (Σ j, Fin (A j).arity) ≃ Fin X.arity := Fintype.equivFin _
    exact preservesLimit_of_preserves_limit_cone (productFanLimit A e) (extendProductLimit F A e)
  exact preservesLimitsOfShape_of_discrete _

private def extendNat {F G : Actions} (α : F ⟶ G) : extend F ⟶ extend G where
  app X := ↾fun a i => α.app (SingleObj.star M) (a i)
  naturality {X Y} f := by
    apply ConcreteCategory.hom_ext
    intro a
    funext j
    exact ConcreteCategory.congr_hom
      (α.naturality (SingleObj.toEnd M (f j).2)) (a (f j).1)

private abbrev extendToModels : Actions ⥤ Models Theory :=
  ObjectProperty.lift _ { obj := extend, map := extendNat } extendPreserves

private abbrev restrictToActions : Models Theory ⥤ Actions :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj unaryInclusion

private noncomputable def modelPowerLimit (F : Models Theory) (X : Theory) :
    IsLimit (Fan.mk (F.obj.obj X) (fun i : Fin X.arity => F.obj.map (projection i))) := by
  letI : PreservesFiniteProducts F.obj := F.property
  exact isLimitFanMkObjOfIsLimit F.obj _ _ (powerLimit X)

private noncomputable def modelPowerIso (F : Models Theory) (X : Theory) :
    F.obj.obj X ≅ (Fin X.arity → F.obj.obj generator) :=
  (modelPowerLimit F X).conePointUniqueUpToIso
    (Types.productLimitCone (fun _ : Fin X.arity => F.obj.obj generator)).isLimit

private theorem modelPowerIso_hom_apply (F : Models Theory) (X : Theory)
    (a : F.obj.obj X) (i : Fin X.arity) :
    (modelPowerIso F X).hom a i = F.obj.map (projection i) a :=
  ConcreteCategory.congr_hom
    (IsLimit.conePointUniqueUpToIso_hom_comp (modelPowerLimit F X)
      (Types.productLimitCone (fun _ : Fin X.arity => F.obj.obj generator)).isLimit ⟨i⟩) a

/-- Every model is reconstructed from its action on the one-variable context. -/
private noncomputable def modelIso (F : Models Theory) :
    F.obj ≅ (extendToModels.obj (restrictToActions.obj F)).obj := by
  refine NatIso.ofComponents (modelPowerIso F) ?_
  intro X Y f
  apply ConcreteCategory.hom_ext
  intro a
  funext j
  change (modelPowerIso F Y).hom (F.obj.map f a) j =
    F.obj.map (unary (f j).2) ((modelPowerIso F X).hom a (f j).1)
  simp only [modelPowerIso_hom_apply, ← types_comp_apply, ← Functor.map_comp, comp_projection]

private noncomputable def modelUnit : 𝟭 (Models Theory) ≅
    restrictToActions ⋙ extendToModels := by
  refine NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (modelIso F)) ?_
  intro F G α
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro a
  funext i
  change (modelPowerIso G X).hom (α.hom.app X a) i =
    α.hom.app generator ((modelPowerIso F X).hom a i)
  simp only [modelPowerIso_hom_apply]
  exact (ConcreteCategory.congr_hom (α.hom.naturality (projection i)) a).symm

private def actionIso (F : Actions) : restrictToActions.obj (extendToModels.obj F) ≅ F := by
  refine NatIso.ofComponents (fun z => ?_) ?_
  · cases z
    exact (Equiv.funUnique (Fin 1) _).toIso
  · rintro ⟨⟩ ⟨⟩ f
    rfl

private def actionCounit : extendToModels ⋙ restrictToActions ≅ 𝟭 Actions :=
  NatIso.ofComponents actionIso (by
    intro F G α
    apply NatTrans.ext
    funext z
    cases z
    rfl)

private noncomputable def modelEquivalence : Models Theory ≌ Actions :=
  CategoryTheory.Equivalence.mk restrictToActions extendToModels modelUnit actionCounit

private theorem modelsCartesianClosed :
    ∃ _ : CartesianMonoidalCategory (Models Theory), Nonempty (MonoidalClosed (Models Theory)) := by
  let e := modelEquivalence
  let : HasFiniteProducts (Models Theory) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let _ := CartesianMonoidalCategory.ofHasFiniteProducts (C := Models Theory)
  exact ⟨inferInstance, ⟨cartesianClosedOfEquiv e.symm⟩⟩

private theorem notCommutative : ¬ IsCommutative Theory generator := by
  intro hc
  let a : M := fun _ => false
  let b : M := fun _ => true
  let p := Pi.π (fun _ : Fin 1 => generator) 0
  let δ : generator ⟶ ∏ᶜ fun _ : Fin 1 × Fin 1 => generator := Pi.lift (fun _ => 𝟙 _)
  have h := hc 1 1 (p ≫ unary a) (p ≫ unary b)
  have h' : unary b ≫ unary a = unary a ≫ unary b := by
    simpa only [p, δ, Category.assoc, Pi.lift_π_assoc, Pi.lift_π, Category.id_comp]
      using congrArg (fun k => δ ≫ k) h
  have hBool := congrArg (fun (k : generator ⟶ generator) => (k 0).2 false) h'
  exact Bool.noConfusion hBool

end OMA.Mo293894

open OMA.Mo293894 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293894.main) := by
  intro h
  exact notCommutative (h Theory generator isPower modelsCartesianClosed)
