import OMAStatements.S_arxiv_2311_00200
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_00200.main := by
  classical
  intro C _ X A B
  apply IsPushout.mk'
  · rfl
  · intro T φ ψ hA hB
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    rcases (show x.1 ∈ A.obj U ∨ x.1 ∈ B.obj U from x.2) with hx | hx
    · exact types_congr_hom (NatTrans.congr_app hA U) ⟨x.1, hx⟩
    · exact types_congr_hom (NatTrans.congr_app hB U) ⟨x.1, hx⟩
  · intro T a b hab
    let glue (U : Cᵒᵖ) (x : (A ⊔ B).toFunctor.obj U) : T.obj U :=
      if hx : x.1 ∈ A.obj U then a.app U ⟨x.1, hx⟩
      else b.app U ⟨x.1, x.2.resolve_left hx⟩
    have glue_left (U : Cᵒᵖ) (x : (A ⊔ B).toFunctor.obj U) (hx : x.1 ∈ A.obj U) :
        glue U x = a.app U ⟨x.1, hx⟩ := dif_pos hx
    have glue_right (U : Cᵒᵖ) (x : (A ⊔ B).toFunctor.obj U) (hx : x.1 ∈ B.obj U) :
        glue U x = b.app U ⟨x.1, hx⟩ := by
      by_cases h : x.1 ∈ A.obj U
      · rw [glue_left U x h]
        exact types_congr_hom (NatTrans.congr_app hab U) ⟨x.1, h, hx⟩
      · exact dif_neg h
    let desc : (A ⊔ B).toFunctor ⟶ T :=
      { app U := TypeCat.ofHom (glue U)
        naturality := by
          intro U V f
          apply ConcreteCategory.hom_ext
          intro x
          change glue V ((A ⊔ B).toFunctor.map f x) = T.map f (glue U x)
          rcases (show x.1 ∈ A.obj U ∨ x.1 ∈ B.obj U from x.2) with hx | hx
          · rw [glue_left V ((A ⊔ B).toFunctor.map f x) (A.map f hx), glue_left U x hx]
            exact NatTrans.naturality_apply a f ⟨x.1, hx⟩
          · rw [glue_right V ((A ⊔ B).toFunctor.map f x) (B.map f hx), glue_right U x hx]
            exact NatTrans.naturality_apply b f ⟨x.1, hx⟩ }
    refine ⟨desc, ?_, ?_⟩
    · apply NatTrans.ext
      funext U
      exact ConcreteCategory.hom_ext _ _ fun x ↦ glue_left U _ x.2
    · apply NatTrans.ext
      funext U
      exact ConcreteCategory.hom_ext _ _ fun x ↦ glue_right U _ x.2
