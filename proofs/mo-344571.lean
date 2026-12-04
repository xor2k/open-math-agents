import OMAStatements.S_mo_344571
open OMA.S_mo_344571
open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OMACounterexample

inductive Line : Type 1
  | point

instance : Category.{0} Line where
  Hom _ _ := ℚ
  id _ := 1
  comp f g := f * g
  id_comp := by intros; apply one_mul
  comp_id := by intros; apply mul_one
  assoc := by intros; apply mul_assoc

instance : Preadditive Line where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp := by
    intro X Y Z f g h
    change ℚ at f g h
    exact add_mul f g h
  comp_add := by
    intro X Y Z f g h
    change ℚ at f g h
    exact mul_add f g h

instance : Linear ℚ Line where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp := by
    intro X Y Z a f g
    change ℚ at f g
    change (a * f) * g = a * (f * g)
    ring
  comp_smul := by
    intro X Y Z f a g
    change ℚ at f g
    change f * (a * g) = a * (f * g)
    ring

instance : MonoidalCategory Line where
  tensorObj _ _ := Line.point
  whiskerLeft := fun _ {_ _} f => f
  whiskerRight := fun {_ _} f _ => f
  tensorHom f g := (show ℚ from f) * (show ℚ from g)
  tensorUnit := Line.point
  associator _ _ _ := Iso.refl _
  leftUnitor _ := ⟨(1 : ℚ), (1 : ℚ), one_mul (1 : ℚ), one_mul (1 : ℚ)⟩
  rightUnitor _ := ⟨(1 : ℚ), (1 : ℚ), one_mul (1 : ℚ), one_mul (1 : ℚ)⟩
  tensorHom_def := by intros; rfl
  id_tensorHom_id := by intros; exact one_mul (1 : ℚ)
  tensorHom_comp_tensorHom := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂
    change ℚ at f₁ f₂ g₁ g₂
    change (f₁ * f₂) * (g₁ * g₂) = (f₁ * g₁) * (f₂ * g₂)
    ring
  whiskerLeft_id := by intros; rfl
  id_whiskerRight := by intros; rfl
  associator_naturality := by
    intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
    change ℚ at f₁ f₂ f₃
    change (f₁ * f₂ * f₃) * 1 = 1 * (f₁ * (f₂ * f₃))
    ring
  leftUnitor_naturality := by
    intro X Y f
    change ℚ at f
    change f * 1 = 1 * f
    ring
  rightUnitor_naturality := by
    intro X Y f
    change ℚ at f
    change f * 1 = 1 * f
    ring
  pentagon := by
    intros
    change (1 : ℚ) * (1 * 1) = 1 * 1
    simp
  triangle := by
    intros
    change (1 : ℚ) * 1 = 1
    simp

instance : MonoidalPreadditive Line where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

instance : MonoidalLinear ℚ Line where
  whiskerLeft_smul := by intros; rfl
  smul_whiskerRight := by intros; rfl

instance : ExactPairing Line.point Line.point where
  coevaluation' := (1 : ℚ)
  evaluation' := (1 : ℚ)
  coevaluation_evaluation' := by
    change (1 : ℚ) * (1 * 1) = 1 * 1
    simp
  evaluation_coevaluation' := by
    change (1 : ℚ) * (1 * 1) = 1 * 1
    simp

instance : RigidCategory Line where
  toLeftRigidCategory := @LeftRigidCategory.mk _ _ _ (fun X => by
    cases X
    exact @HasLeftDual.mk _ _ _ _ Line.point inferInstance)
  toRightRigidCategory := @RightRigidCategory.mk _ _ _ (fun X => by
    cases X
    exact @HasRightDual.mk _ _ _ _ Line.point inferInstance)

def scalarHom (a : ℚ) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ a)

@[simp] lemma scalarHom_apply (a x : ℚ) : (scalarHom a).hom x = x * a := rfl

def fiber : Line ⥤ ModuleCat.{0} ℚ where
  obj _ := ModuleCat.of ℚ ℚ
  map f := scalarHom f
  map_id := by
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ℚ at x
    change x * 1 = x
    exact mul_one _
  map_comp := by
    intro X Y Z f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ℚ at f g x
    change x * (f * g) = (x * f) * g
    exact (mul_assoc _ _ _).symm

instance : fiber.Faithful where
  map_injective := by
    intro X Y f g h
    change scalarHom f = scalarHom g at h
    have H := congrArg (fun t : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => t.hom (1 : ℚ)) h
    change (1 : ℚ) * f = 1 * g at H
    simpa only [one_mul] using H

instance : fiber.Linear ℚ where
  map_smul := by
    intro X Y f a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ℚ at f x
    change x * (a * f) = a * (x * f)
    ring

noncomputable def fiberCore : fiber.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := λ_ (𝟙_ (ModuleCat.{0} ℚ))
  μIso_hom_natural_left := by
    intro X Y f Z
    change scalarHom f ▷ (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ scalarHom f
    rw [unitors_equal]
    exact rightUnitor_naturality _
  μIso_hom_natural_right := by
    intro Z X Y f
    change (𝟙_ (ModuleCat.{0} ℚ)) ◁ scalarHom f ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ scalarHom f
    exact leftUnitor_naturality _
  associativity := by
    intro X Y Z
    have h : scalarHom 1 = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := fiber.map_id Line.point
    let U := 𝟙_ (ModuleCat.{0} ℚ)
    change (λ_ U).hom ▷ U ≫ (λ_ U).hom ≫ scalarHom 1 =
      (α_ U U U).hom ≫ U ◁ (λ_ U).hom ≫ (λ_ U).hom
    have htriangle : (λ_ U).hom ▷ U = (α_ U U U).hom ≫ U ◁ (λ_ U).hom :=
      (congrArg (fun f => f ▷ U) (unitors_equal (C := ModuleCat.{0} ℚ))).trans
        (triangle U U).symm
    rw [h, Category.comp_id, htriangle, Category.assoc]
  left_unitality := by
    intro X
    have h : scalarHom 1 = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := fiber.map_id Line.point
    let U := 𝟙_ (ModuleCat.{0} ℚ)
    change (λ_ U).hom = (𝟙 U) ▷ U ≫ (λ_ U).hom ≫ scalarHom 1
    rw [h, Category.comp_id, id_whiskerRight, Category.id_comp]
  right_unitality := by
    intro X
    have h : scalarHom 1 = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := fiber.map_id Line.point
    let U := 𝟙_ (ModuleCat.{0} ℚ)
    change (ρ_ U).hom = U ◁ (𝟙 U) ≫ (λ_ U).hom ≫ scalarHom 1
    rw [h, Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact unitors_equal.symm

noncomputable instance : fiber.Monoidal := fiberCore.toMonoidal

end OMACounterexample

open OMACounterexample CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344571.main) := by
  intro h
  have hf (X : Line) : Module.Finite ℚ (fiber.obj X) ∧ Module.Projective ℚ (fiber.obj X) := by
    change Module.Finite ℚ ℚ ∧ Module.Projective ℚ ℚ
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨B, rB, bB, mB, e, he⟩ := h ℚ Line fiber hf
  let Z : ModuleCat.{0} B := ModuleCat.of B PUnit
  have hZ : Limits.IsZero Z := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  have hx : e.inverse.obj Z = Line.point := by cases e.inverse.obj Z; rfl
  have hz : Limits.IsZero (e.functor.obj Line.point) := by
    rw [← hx]
    exact hZ.of_iso (e.counitIso.app Z)
  have heq : (𝟙 Line.point) = (0 : Line.point ⟶ Line.point) :=
    e.functor.map_injective (hz.eq_of_src _ _)
  have hh : (1 : ℚ) = 0 := heq
  exact one_ne_zero hh
