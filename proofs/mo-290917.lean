import OMAStatements.S_mo_290917

open OMA.S_mo_290917
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290917.main := by
  intro A B C _ _ _ f g h η
  constructor
  · intro hKan k
    letI : h.IsLeftKanExtension η := hKan
    exact (h.homEquivOfIsLeftKanExtension η k).bijective
  · intro bij
    have lifts (X : Functor.LeftExtension g f) :
        ∃ β : h ⟶ X.right, η ≫ Functor.whiskerLeft g β = X.hom :=
      (bij X.right).2 X.hom
    choose β hβ using lifts
    let desc (X : Functor.LeftExtension g f) : Functor.LeftExtension.mk h η ⟶ X :=
      StructuredArrow.homMk (β X) (hβ X)
    refine ⟨⟨Limits.IsInitial.ofUniqueHom desc ?_⟩⟩
    intro X m
    apply StructuredArrow.ext
    change m.right = β X
    have hm : η ≫ Functor.whiskerLeft g m.right = X.hom := StructuredArrow.w m
    exact (bij X.right).1 (hm.trans (hβ X).symm)
