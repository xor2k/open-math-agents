import OMAStatements.S_mo_44893

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro hYoneda
  let F : Type ⥤ Type :=
    yoneda ⋙ (evaluation (Typeᵒᵖ) Type).obj (Opposite.op (PEmpty : Type))
  have : PreservesColimit (pair (PUnit : Type) (PUnit : Type)) F := by
    dsimp [F]
    infer_instance
  let hc := isColimitOfHasBinaryCoproductOfPreservesColimit F (PUnit : Type) (PUnit : Type)
  let left : F.obj (PUnit : Type) ⟶ (Bool : Type) := TypeCat.ofHom (fun _ => false)
  let right : F.obj (PUnit : Type) ⟶ (Bool : Type) := TypeCat.ofHom (fun _ => true)
  let x : F.obj (PUnit : Type) := Types.isInitialPEmpty.to _
  have heq : F.map (coprod.inl : (PUnit : Type) ⟶ (PUnit : Type) ⨿ (PUnit : Type)) x =
      F.map coprod.inr x := Types.isInitialPEmpty.hom_ext _ _
  have hleft := types_congr_hom (BinaryCofan.IsColimit.inl_desc hc left right) x
  have hright := types_congr_hom (BinaryCofan.IsColimit.inr_desc hc left right) x
  change BinaryCofan.IsColimit.desc hc left right (F.map coprod.inl x) = false at hleft
  change BinaryCofan.IsColimit.desc hc left right (F.map coprod.inr x) = true at hright
  rw [heq] at hleft
  have hbool : false = true := hleft.symm.trans hright
  cases hbool
