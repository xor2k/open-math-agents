import OMAStatements.S_mo_404952

open OMA.S_mo_404952

open CategoryTheory MonoidalCategory Functor Functor.LaxMonoidal Functor.OplaxMonoidal Opposite

namespace OMA.P_mo_404952

universe v₁ v₂

variable {C E : Type} [Category.{v₁} C] [Category.{v₂} E] [MonoidalCategory C] [MonoidalCategory E]

instance opMonoidal (F : C ⥤ E) [F.Monoidal] : F.op.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).symm.op
      μIso := fun X Y => (Functor.Monoidal.μIso F X.unop Y.unop).symm.op
      μIso_hom_natural_left := fun f X' => Quiver.Hom.unop_inj (by
        simpa using (δ_natural_left F f.unop X'.unop).symm)
      μIso_hom_natural_right := fun X' f => Quiver.Hom.unop_inj (by
        simpa using (δ_natural_right F X'.unop f.unop).symm)
      associativity := fun X Y Z => Quiver.Hom.unop_inj (by
        simpa using OplaxMonoidal.associativity_inv F X.unop Y.unop Z.unop)
      left_unitality := fun X => Quiver.Hom.unop_inj (by
        simp)
      right_unitality := fun X => Quiver.Hom.unop_inj (by
        simp) }

instance opBraided [BraidedCategory C] [BraidedCategory E] (F : C ⥤ E) [F.Braided] : F.op.Braided :=
  { opMonoidal F with
    braided := fun X Y => Quiver.Hom.unop_inj (by
      have key : ∀ P Q : C, F.map (β_ P Q).hom ≫ δ F Q P = δ F P Q ≫ (β_ (F.obj P) (F.obj Q)).hom := by
        intro P Q
        rw [← cancel_epi (μ F P Q), Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ,
          Functor.Monoidal.μ_δ_assoc, Category.comp_id]
      exact key Y.unop X.unop) }

instance opSymm [SymmetricCategory C] : SymmetricCategory Cᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (by
    change (β_ X.unop Y.unop).hom ≫ (β_ Y.unop X.unop).hom = 𝟙 _
    exact SymmetricCategory.symmetry _ _)

end OMA.P_mo_404952

open OMA.P_mo_404952 in
theorem OMA.solution : type_of% @OMA.S_mo_404952.main := by
  intro C E _ _ _ _ _ _ DX DY upper _ lower proj L adj
  let _ : SymmetricCategory (Monoidal.Transported DX) :=
    SymmetricCategory.ofFaithful (Monoidal.equivalenceTransported DX).inverse
  let _ : upper.op.Braided := opBraided upper
  refine ⟨fun M N => rfl, fun M N => ?_, ?_, ?_⟩
  · exact SymmetricCategory.symmetry M N
  · intro M
    let A : C := (DX.inverse.obj M).unop
    refine ⟨(DX.inverse ⋙ (L A).op ⋙ DX.functor : C ⥤ C), ⟨?_⟩⟩
    let h := (DX.symm.toAdjunction.comp ((adj A).op.comp DX.toAdjunction))
    refine h.ofNatIsoLeft (NatIso.ofComponents (fun N => Iso.refl _) (fun f => ?_))
    simp only [Iso.refl_hom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let pull : Monoidal.Transported DX ⥤ Monoidal.Transported DY :=
      (Monoidal.equivalenceTransported DX).inverse ⋙ upper.op ⋙ (Monoidal.equivalenceTransported DY).functor
    let push : Monoidal.Transported DY ⥤ Monoidal.Transported DX :=
      (DY.inverse ⋙ lower.op ⋙ DX.functor : E ⥤ C)
    refine ⟨pull, push, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨inferInstance⟩, ?_⟩
    intro M N
    let A : C := (DX.inverse.obj M).unop
    let B : E := (DY.inverse.obj N).unop
    have e1 : DY.inverse.obj (DY.functor.obj (DY.inverse.obj (pull.obj M) ⊗ DY.inverse.obj N)) ≅
        Opposite.op (upper.obj A ⊗ B) :=
      (DY.unitIso.app (DY.inverse.obj (pull.obj M) ⊗ DY.inverse.obj N)).symm ≪≫
        tensorIso ((DY.unitIso.app (Opposite.op (upper.obj A))).symm) (Iso.refl (DY.inverse.obj N))
    have e2 : DX.inverse.obj M ⊗ DX.inverse.obj (DX.functor.obj (Opposite.op (lower.obj B))) ≅
        Opposite.op (A ⊗ lower.obj B) :=
      tensorIso (Iso.refl (DX.inverse.obj M)) ((DX.unitIso.app (Opposite.op (lower.obj B))).symm)
    have total : lower.op.obj (DY.inverse.obj (DY.functor.obj (DY.inverse.obj (pull.obj M) ⊗ DY.inverse.obj N))) ≅
        DX.inverse.obj M ⊗ DX.inverse.obj (DX.functor.obj (Opposite.op (lower.obj B))) :=
      lower.op.mapIso e1 ≪≫ (proj A B).op.symm ≪≫ e2.symm
    have r := DX.functor.mapIso total
    exact Nonempty.intro r
