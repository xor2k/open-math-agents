import OMAStatements.S_mo_268412
open OMA.S_mo_268412
open CategoryTheory Limits HomotopicalAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_268412.main := by
  intro C _ _ _ X Y _ f g h
  let W := weakEquivalences C
  let V := MorphismProperty.under W (X := ⊥_ C)
  let E := Under.equivalenceOfIsInitial (initialIsInitial (C := C))
  let P := Under.forget (⊥_ C)
  let F := forgetPointedHoCat (C := C)
  have hInv : W.IsInvertedBy (E.inverse ⋙ V.Q) := by
    intro A B k hk
    apply V.Q_inverts
    exact hk
  let G := Localization.Construction.lift (E.inverse ⋙ V.Q) hInv
  have hF : V.Q ⋙ F = P ⋙ W.Q := Localization.Construction.fac _ _
  have hG : W.Q ⋙ G = E.inverse ⋙ V.Q := Localization.Construction.fac _ _
  have hcomp : V.Q ⋙ (F ⋙ G) ≅ V.Q := by
    rw [← Functor.assoc, hF, Functor.assoc, hG, ← Functor.assoc]
    exact ((Functor.whiskeringRight _ _ _).obj V.Q).mapIso E.unitIso.symm ≪≫
      Functor.leftUnitor V.Q
  let e := Localization.liftNatIso V.Q V V.Q V.Q (F ⋙ G) (𝟭 _)
    (h₁ := ⟨hcomp⟩) (h₂ := ⟨Functor.rightUnitor V.Q⟩) (Iso.refl _)
  have hmap : (F ⋙ G).map f = (F ⋙ G).map g := by
    exact congrArg (fun k => G.map k) h
  apply (cancel_epi (e.hom.app _)).mp
  calc
    _ = (F ⋙ G).map f ≫ e.hom.app _ := (e.hom.naturality f).symm
    _ = (F ⋙ G).map g ≫ e.hom.app _ := by rw [hmap]
    _ = _ := e.hom.naturality g
