import OMAStatements.S_mo_81036
import Mathlib.Algebra.PresentedMonoid.Basic

open CategoryTheory

namespace OMA.S_mo_81036.Helper

def Mor (C : Type) [Category.{0} C] : Type := (X : C) × (Y : C) × (X ⟶ Y)

inductive Rel (C : Type) [Category.{0} C] :
    FreeMonoid (Mor C) → FreeMonoid (Mor C) → Prop
  | id (X : C) : Rel C (FreeMonoid.of ⟨X, X, 𝟙 X⟩) 1
  | comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      Rel C (FreeMonoid.of ⟨X, Z, f ≫ g⟩)
        (FreeMonoid.of ⟨Y, Z, g⟩ * FreeMonoid.of ⟨X, Y, f⟩)

def eta (C : Type) [Category.{0} C] : C ⥤ SingleObj (PresentedMonoid (Rel C)) where
  obj _ := SingleObj.star _
  map {X Y} f := PresentedMonoid.of (Rel C) ⟨X, Y, f⟩
  map_id X := PresentedMonoid.mk_eq_mk_of_rel (Rel.id X)
  map_comp f g := PresentedMonoid.mk_eq_mk_of_rel (Rel.comp f g)

end OMA.S_mo_81036.Helper

open OMA.S_mo_81036.Helper

theorem OMA.solution : type_of% @OMA.S_mo_81036.main := by
  intro C _
  refine ⟨PresentedMonoid (Rel C), inferInstance, eta C, ?_⟩
  intro M _ F
  let v : Mor C → M := fun a => F.map a.2.2
  have h : ∀ x y, Rel C x y → FreeMonoid.lift v x = FreeMonoid.lift v y := by
    intro x y r
    cases r with
    | id X =>
      rw [map_one]
      exact F.map_id X
    | comp f g =>
      rw [map_mul]
      exact F.map_comp f g
  refine ⟨PresentedMonoid.lift v h, ?_, ?_⟩
  · intro X Y f
    rfl
  · intro φ hφ
    exact PresentedMonoid.toMonoid.unique v h φ (fun a => hφ a.2.2)
