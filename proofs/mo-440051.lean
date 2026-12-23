import OMAStatements.S_mo_440051

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open OMA.S_mo_440051

namespace OMA_Helpers

variable {C : Type} [Category C] [MonoidalCategory C] {U Z : C} (u : U ≅ 𝟙_ C)
  {F : C ⥤ C} (s : tensorLeft Z ≅ F)

noncomputable def dualMap (X D : C) [ExactPairing X D] :
    (X ⟶ Z) ≃ (U ⟶ F.obj D) :=
  ((Iso.homCongr (λ_ X).symm (Iso.refl Z)).trans
    (tensorRightHomEquiv _ X D Z)).trans (Iso.homCongr u.symm (s.app D))

lemma dualMap_apply {X D : C} [ExactPairing X D] (y : X ⟶ Z) :
    dualMap u s X D y = u.hom ≫ η_ X D ≫ y ▷ D ≫ s.hom.app D := by
  simp only [dualMap, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id, Iso.app_hom]
  rw [← tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := D),
    Equiv.apply_symm_apply, Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C]

noncomputable def dualAdd (X D : C) [ExactPairing X D] :
    (X ⟶ Z) ≃+ (U ⟶ F.obj D) where
  toEquiv := dualMap u s X D
  map_add' x y := by
    change dualMap u s X D (x + y) = dualMap u s X D x + dualMap u s X D y
    simp only [dualMap_apply, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]

lemma natural {X Y D E : C} [ExactPairing X D] [ExactPairing Y E]
    (f : X ⟶ Y) (g : E ⟶ D)
    (h : η_ Y E ≫ Y ◁ g = η_ X D ≫ f ▷ D) (y : Y ⟶ Z) :
    dualAdd u s X D (f ≫ y) = dualAdd u s Y E y ≫ F.map g := by
  change dualMap u s X D _ = dualMap u s Y E _ ≫ _
  have hs : Z ◁ g ≫ s.hom.app D = s.hom.app E ≫ F.map g := s.hom.naturality g
  simp only [dualMap_apply, comp_whiskerRight, Category.assoc]
  rw [← hs, ← whisker_exchange_assoc, reassoc_of% h]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_440051.main := by
  intro A cat ab ext der mon pre U u D pair n s
  let e (M : A) : Ext.{0} M U n ≃+ Ext.{0} U (D M) n :=
    (Ext.homAddEquiv.trans (dualAdd u s ((heart A).obj M) ((heart A).obj (D M)))).trans
      Ext.homAddEquiv.symm
  refine ⟨e, ?_⟩
  intro M N f g h y
  have he (P : A) (z : Ext.{0} P U n) :
      (e P z).hom = dualAdd u s ((heart A).obj P) ((heart A).obj (D P)) z.hom :=
    Ext.homAddEquiv.apply_symm_apply _
  apply Ext.ext
  rw [he, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
    Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, he]
  exact natural u s ((heart A).map f) ((heart A).map g) h y.hom
