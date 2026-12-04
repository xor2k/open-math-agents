import OMAStatements.S_mo_135135

open OMA.S_mo_135135
open CategoryTheory

namespace Mo135135

def simplexPoint : SimplexCategoryᵒᵖ := Opposite.op (SimplexCategory.mk 0)

abbrev shapePoint : Shapeᵒᵖ := inclusion.op.obj simplexPoint

def shapeArrow (X : Shapeᵒᵖ) : shapePoint ⟶ X :=
  (show X.unop ⟶ shapePoint.unop from fun _ => 0).op

def simplexArrow (X : SimplexCategoryᵒᵖ) : simplexPoint ⟶ X :=
  (show X.unop ⟶ simplexPoint.unop from
    SimplexCategory.Hom.mk
      { toFun := fun _ => 0, monotone' := fun _ _ _ => le_rfl }).op

lemma shapeArrow_unique (X : Shapeᵒᵖ) (f g : shapePoint ⟶ X) : f = g := by
  apply Quiver.Hom.unop_inj
  exact @Subsingleton.elim (Fin (X.unop.dim + 1) → Fin 1) inferInstance _ _

def extendConst (A : Type) (X : Shapeᵒᵖ ⥤ Type)
    (f : L.obj ((Functor.const Shapeᵒᵖ).obj A) ⟶ L.obj X) :
    (Functor.const Shapeᵒᵖ).obj A ⟶ X where
  app j := f.app simplexPoint ≫ X.map (shapeArrow j)
  naturality {i j} g := by
    change 𝟙 A ≫ (f.app simplexPoint ≫ X.map (shapeArrow j)) =
      (f.app simplexPoint ≫ X.map (shapeArrow i)) ≫ X.map g
    rw [Category.id_comp, Category.assoc, ← X.map_comp,
      shapeArrow_unique _ (shapeArrow i ≫ g) (shapeArrow j)]

lemma const_map_surjective (A : Type) (X : Shapeᵒᵖ ⥤ Type) :
    Function.Surjective (fun f : (Functor.const Shapeᵒᵖ).obj A ⟶ X => L.map f) := by
  intro f
  refine ⟨extendConst A X f, ?_⟩
  ext j : 1
  change f.app simplexPoint ≫ X.map (shapeArrow (inclusion.op.obj j)) = f.app j
  have h := f.naturality (simplexArrow j)
  change 𝟙 A ≫ f.app j =
    f.app simplexPoint ≫ X.map (inclusion.op.map (simplexArrow j)) at h
  rw [shapeArrow_unique _ (shapeArrow _) (inclusion.op.map (simplexArrow j))]
  simpa only [Category.id_comp] using h.symm

lemma unit_iso_of_surjective {C D : Type*} [Category C] [Category D]
    {l : C ⥤ D} {r : D ⥤ C} (a : l ⊣ r) (U : D)
    (h : Function.Surjective (fun f : U ⟶ l.obj (r.obj U) => r.map f)) :
    IsIso (a.unit.app (r.obj U)) := by
  obtain ⟨s, hs⟩ := h (a.unit.app (r.obj U))
  change r.map s = a.unit.app (r.obj U) at hs
  have he : a.counit.app U ≫ s = 𝟙 (l.obj (r.obj U)) := by
    apply (a.homEquiv (r.obj U) (l.obj (r.obj U))).injective
    simp only [Adjunction.homEquiv_unit, r.map_comp, ← Category.assoc,
      a.right_triangle_components, Category.id_comp, hs]
    rw [r.map_id (l.obj (r.obj U))]
    exact (Category.comp_id (a.unit.app (r.obj U))).symm
  refine ⟨⟨r.map (a.counit.app U), a.right_triangle_components U, ?_⟩⟩
  rw [← hs, ← r.map_comp, he]
  exact r.map_id (l.obj (r.obj U))

end Mo135135

theorem OMA.solution : type_of% @OMA.S_mo_135135.main := by
  intro A
  change IsIso (adj.unit.app (L.obj ((Functor.const Shapeᵒᵖ).obj A)))
  exact Mo135135.unit_iso_of_surjective adj _ (Mo135135.const_map_surjective A _)
