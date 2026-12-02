import OMAStatements.S_mo_334438
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  refine ⟨{
    toCategoryStruct := OMA.S_mo_334438.additiveCategoryStruct
    id_comp := by
      intro X Y f
      exact ObjectProperty.FullSubcategory.ext (Functor.id_comp f.obj)
    comp_id := by
      intro X Y f
      exact ObjectProperty.FullSubcategory.ext (Functor.comp_id f.obj)
    assoc := by
      intro W X Y Z f g h
      exact ObjectProperty.FullSubcategory.ext (Functor.assoc f.obj g.obj h.obj)
  }, rfl⟩
