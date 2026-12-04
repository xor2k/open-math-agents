import OMAStatements.S_mo_220177

open OMA.S_mo_220177
open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.Mo220177

noncomputable def testMap {C J : Type} [SmallCategory C] [SmallCategory J]
    {D : J ⥤ C} (c : Cocone D) :
    colimit (D ⋙ uliftYoneda.{u}) ⟶ uliftYoneda.{u}.obj c.pt :=
  colimit.desc _ (uliftYoneda.{u}.mapCocone c)

abbrev sectionCocone {C J : Type} [SmallCategory C] [SmallCategory J]
    (D : J ⥤ C) (X : Cᵒᵖ ⥤ Type u) (s : (D.op ⋙ X).sections) :
    Cocone (D ⋙ uliftYoneda.{u}) where
  pt := X
  ι :=
    { app := fun j => (uliftYonedaEquiv (F := X)).symm (s.1 (Opposite.op j))
      naturality := by
        intro i j f
        change _ = (uliftYonedaEquiv (F := X)).symm (s.1 (Opposite.op i)) ≫ 𝟙 X
        rw [Category.comp_id]
        apply (uliftYonedaEquiv (F := X)).injective
        change uliftYonedaEquiv (uliftYoneda.{u}.map (D.map f) ≫ _) = _
        have h := uliftYonedaEquiv_naturality
          ((uliftYonedaEquiv (X := D.obj j) (F := X)).symm (s.1 (Opposite.op j)))
          (D.map f).op
        rw [Equiv.apply_symm_apply] at h ⊢
        exact h.symm.trans (s.2 f.op) }

noncomputable def sectionsEquiv {C J : Type} [SmallCategory C] [SmallCategory J]
    (D : J ⥤ C) (X : Cᵒᵖ ⥤ Type u) :
    (colimit (D ⋙ uliftYoneda.{u}) ⟶ X) ≃ (D.op ⋙ X).sections where
  toFun g := ⟨fun j => uliftYonedaEquiv (F := X)
    (colimit.ι (D ⋙ uliftYoneda.{u}) j.unop ≫ g), by
    intro i j f
    change X.map (D.map f.unop).op
        (uliftYonedaEquiv (F := X) (colimit.ι (D ⋙ uliftYoneda.{u}) i.unop ≫ g)) =
      uliftYonedaEquiv (F := X) (colimit.ι (D ⋙ uliftYoneda.{u}) j.unop ≫ g)
    rw [uliftYonedaEquiv_naturality, ← Category.assoc]
    change uliftYonedaEquiv (F := X)
      (((D ⋙ uliftYoneda.{u}).map f.unop ≫ colimit.ι _ i.unop) ≫ g) = _
    rw [colimit.w]⟩
  invFun s := colimit.desc _ (sectionCocone D X s)
  left_inv g := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc]
    exact uliftYonedaEquiv.symm_apply_apply _
  right_inv s := by
    apply Subtype.ext
    funext j
    change uliftYonedaEquiv (F := X) (colimit.ι (D ⋙ uliftYoneda.{u}) j.unop ≫
      colimit.desc _ (sectionCocone D X s)) = s.1 j
    rw [colimit.ι_desc]
    exact uliftYonedaEquiv.apply_symm_apply _

lemma testMap_iff {C J : Type} [SmallCategory C] [SmallCategory J]
    {D : J ⥤ C} (c : Cocone D) (X : Cᵒᵖ ⥤ Type u) :
    Function.Bijective (fun g : uliftYoneda.{u}.obj c.pt ⟶ X => testMap c ≫ g) ↔
      Nonempty (IsLimit (X.mapCone c.op)) := by
  let e := sectionsEquiv D X
  have he : (fun g : uliftYoneda.{u}.obj c.pt ⟶ X => e (testMap c ≫ g)) =
      (Types.sectionOfCone (X.mapCone c.op)) ∘ uliftYonedaEquiv := by
    funext g
    apply Subtype.ext
    funext j
    change uliftYonedaEquiv (F := X) (colimit.ι (D ⋙ uliftYoneda.{u}) j.unop ≫ (testMap c ≫ g)) =
      X.map (c.ι.app j.unop).op (uliftYonedaEquiv g)
    rw [← Category.assoc, testMap, colimit.ι_desc]
    exact (uliftYonedaEquiv_naturality g (c.ι.app j.unop).op).symm
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  constructor
  · intro h
    have hh := e.bijective.comp h
    change Function.Bijective (fun g => e (testMap c ≫ g)) at hh
    rw [he] at hh
    exact (Function.Bijective.of_comp_iff _ uliftYonedaEquiv.bijective).mp hh
  · intro h
    have hh := h.comp (uliftYonedaEquiv (X := c.pt) (F := X)).bijective
    rw [← he] at hh
    simpa [Function.comp_def] using e.symm.bijective.comp hh

noncomputable def testProperty (n : ℕ) : MorphismProperty (GridPresheaf.{u} n) :=
  MorphismProperty.ofHoms (fun t : ULift.{u} (TestIndex n) => testMap (gridCocone t.down))

lemma testProperty_isLocal (n : ℕ) :
    (testProperty.{u} n).isLocal = segalObjects.{u} n := by
  funext X
  apply propext
  rw [MorphismProperty.isLocal_iff]
  constructor
  · intro h t
    apply (testMap_iff (gridCocone t) X).mp
    exact h _ (MorphismProperty.ofHoms.mk (ULift.up t))
  · intro h A B f hf
    change MorphismProperty.ofHoms _ f at hf
    cases hf with
    | mk t => exact (testMap_iff (gridCocone t.down) X).mpr (h t.down)

abbrev ShapeArrows := Σ m : ℕ, Arrow (WalkingMultispan (stringShape m))

lemma testProperty_colimits (n : ℕ) :
    HasColimitsOfSize.{u, u} (testProperty.{u} n).isLocal.FullSubcategory := by
  let b : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk (ULift.{u} ShapeArrows))
  let κ := Order.succ b
  let : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_left _ _)⟩
  have hb : HasCardinalLT (ULift.{u} ShapeArrows) κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr
      ((le_max_right Cardinal.aleph0 _).trans_lt (Order.lt_succ b))
  have hs (m : ℕ) : HasCardinalLT (Arrow (WalkingMultispan (stringShape m))) κ :=
    hb.of_injective (fun a => ULift.up ⟨m, a⟩) (by intro a a' h; simpa using h)
  let : MorphismProperty.IsSmall.{u} (testProperty.{u} n) := by
    exact MorphismProperty.isSmall_ofHoms _
  have hp (t : TestIndex n) :
      IsCardinalPresentable (colimit (gridDiagram t ⋙ uliftYoneda.{u})) κ := by
    let D := gridDiagram t ⋙ uliftYoneda.{u}
    let (j : WalkingMultispan (stringShape t.2.2)) :
        IsCardinalPresentable (D.obj j) κ := by
      change IsCardinalPresentable (uliftYoneda.{u}.obj ((gridDiagram t).obj j)) κ
      infer_instance
    exact isCardinalPresentable_of_isColimit (colimit.cocone D)
      (colimit.isColimit D) κ (hs t.2.2)
  let : (testProperty.{u} n).isLocal.ι.IsRightAdjoint :=
    MorphismProperty.isRightAdjoint_ι_isLocal _ κ (by
      intro A B f hf
      change MorphismProperty.ofHoms _ f at hf
      cases hf with
      | mk t =>
        refine ⟨hp t.down, ?_⟩
        change IsCardinalPresentable (uliftYoneda.{u}.obj (gridCocone t.down).pt) κ
        infer_instance)
  let R := (testProperty.{u} n).isLocal.ι
  let : Reflective R :=
    { toFull := inferInstance
      toFaithful := inferInstance
      L := R.leftAdjoint
      adj := Adjunction.ofIsRightAdjoint R }
  exact hasColimits_of_reflective R

lemma fold_colimits (n : ℕ) : HasColimitsOfSize.{u, u} (FoldCat.{u} n) :=
  (congrArg (fun P : ObjectProperty (GridPresheaf.{u} n) =>
    HasColimitsOfSize.{u, u} P.FullSubcategory) (testProperty_isLocal n)).mp
      (testProperty_colimits n)

lemma fold_finite_coproducts (n : ℕ) : HasFiniteCoproducts (FoldCat.{u} n) := by
  let : HasColimitsOfSize.{u, u} (FoldCat.{u} n) := fold_colimits n
  let : HasColimitsOfSize.{0, 0} (FoldCat.{u} n) := hasColimitsOfSizeShrink _
  infer_instance

lemma fold_coequalizers (n : ℕ) : HasCoequalizers (FoldCat.{u} n) := by
  let : HasColimitsOfSize.{u, u} (FoldCat.{u} n) := fold_colimits n
  let : HasColimitsOfSize.{0, 0} (FoldCat.{u} n) := hasColimitsOfSizeShrink _
  infer_instance

end OMA.Mo220177

theorem OMA.solution : type_of% @OMA.S_mo_220177.main := by
  intro n
  exact ⟨OMA.Mo220177.fold_colimits n, OMA.Mo220177.fold_finite_coproducts n,
    OMA.Mo220177.fold_coequalizers n⟩
