import OMAStatements.S_mo_313748

open CategoryTheory

namespace CoreLift

variable {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)

lemma liftIso [F.core.Full] {X Y : C} (e : F.obj X ≅ F.obj Y) :
    ∃ i : X ≅ Y, F.map i.hom = e.hom := by
  obtain ⟨i, hi⟩ := F.core.map_surjective (X := Core.mk X) (Y := Core.mk Y)
    (CoreHom.mk (X := F.core.obj (Core.mk X)) (Y := F.core.obj (Core.mk Y)) e)
  exact ⟨i.iso, congrArg (fun k => k.iso.hom) hi⟩

lemma reflectsId [F.core.Faithful] {X : C} (i : X ≅ X)
    (h : F.map i.hom = 𝟙 (F.obj X)) : i.hom = 𝟙 X := by
  have he : (⟨i⟩ : (⟨X⟩ : Core C) ⟶ ⟨X⟩) = 𝟙 (Core.mk X) := by
    apply F.core.map_injective
    rw [F.core.map_id]
    exact Core.hom_ext h
  exact congrArg (fun k => k.iso.hom) he

lemma dense [F.core.EssSurj] (Y : D) : ∃ X, Nonempty (F.obj X ≅ Y) :=
  ⟨(F.core.objPreimage ⟨Y⟩).of, ⟨(F.core.objObjPreimageIso ⟨Y⟩).hom.iso⟩⟩

end CoreLift

open CoreLift

theorem OMA.solution : type_of% @OMA.S_mo_313748.main := by
  intro C D _ _ F hF hA
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨dense F⟩⟩
  · intro X Y f g h
    let e : F.mapArrow.obj (Arrow.mk f) ≅ F.mapArrow.obj (Arrow.mk g) :=
      Arrow.isoMk (Iso.refl (F.obj X)) (Iso.refl (F.obj Y)) (by
        change 𝟙 _ ≫ F.map g = F.map f ≫ 𝟙 _
        simp [h])
    obtain ⟨i, hi⟩ := liftIso F.mapArrow (X := Arrow.mk f) (Y := Arrow.mk g) e
    have hl := reflectsId F (X := X) (asIso i.hom.left) (congrArg (fun k => k.left) hi)
    have hr := reflectsId F (X := Y) (asIso i.hom.right) (congrArg (fun k => k.right) hi)
    have w := Arrow.w i.hom
    change i.hom.left = 𝟙 X at hl
    change i.hom.right = 𝟙 Y at hr
    change i.hom.left ≫ g = f ≫ i.hom.right at w
    simpa [hl, hr] using w.symm
  · intro X Y f
    obtain ⟨a, ⟨e⟩⟩ := dense F.mapArrow (Arrow.mk f)
    obtain ⟨l, hl⟩ := liftIso F (X := X) (Y := a.left) ((Arrow.leftFunc : Arrow D ⥤ D).mapIso e.symm)
    obtain ⟨r, hr⟩ := liftIso F (X := a.right) (Y := Y) ((Arrow.rightFunc : Arrow D ⥤ D).mapIso e)
    refine ⟨l.hom ≫ a.hom ≫ r.hom, ?_⟩
    rw [F.map_comp, F.map_comp, hl, hr]
    exact (Arrow.iso_w e).symm
