import OMAStatements.S_mo_233708
import Mathlib

open CategoryTheory

namespace OMA_Helpers

universe v₁ v₂ u₁ u₂

theorem app_eq {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F ⊣ G') (α : G ⟶ G')
    (h : ∀ X : C, adj.unit.app X ≫ α.app (F.obj X) = adj'.unit.app X) (Y : D) :
    α.app Y = adj'.unit.app (G.obj Y) ≫ G'.map (adj.counit.app Y) := by
  rw [← h, Category.assoc, ← α.naturality, ← Category.assoc,
    adj.right_triangle_components]
  exact (Category.id_comp (α.app Y)).symm

theorem uniq {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (adj' : F ⊣ G') (α α' : G ⟶ G')
    (h : ∀ X : C, adj.unit.app X ≫ α.app (F.obj X) = adj'.unit.app X)
    (h' : ∀ X : C, adj.unit.app X ≫ α'.app (F.obj X) = adj'.unit.app X) : α = α' := by
  ext Y
  rw [app_eq adj adj' α h, app_eq adj adj' α' h']

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_233708.main := by
  intro C _ D _ F G G' G'' adj adj' adj''
  refine ⟨⟨adj.rightAdjointUniq adj', fun X => ?_⟩, OMA_Helpers.uniq adj adj', ?_⟩
  · exact Adjunction.unit_rightAdjointUniq_hom_app adj adj' X
  · intro α β γ hα hβ hγ
    refine OMA_Helpers.uniq adj adj'' _ _ (fun X => ?_) hγ
    rw [NatTrans.comp_app, ← Category.assoc, hα, hβ]
