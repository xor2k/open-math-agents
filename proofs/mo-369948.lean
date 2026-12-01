import OMAStatements.S_mo_369948
import Mathlib

namespace OMA.P_mo_369948

open CategoryTheory CategoryTheory.Limits Opposite

variable {A B : Type} [SmallCategory A] [Category.{0} B]

private theorem retract_of_leftKanExtension (i : A ⥤ B) (b : B) (L : B ⥤ Type)
    (α : i ⋙ coyoneda.obj (op b) ⟶ i ⋙ L) [L.IsLeftKanExtension α]
    (e : L ≅ coyoneda.obj (op b)) : ∃ a : A, Nonempty (Retract b (i.obj a)) := by
  let S : Subfunctor (coyoneda.obj (op b)) :=
    { obj := fun Y f ↦ ∃ (a : A) (s : b ⟶ i.obj a) (r : i.obj a ⟶ Y), s ≫ r = f
      map := by
        rintro Y Z g f ⟨a, s, r, rfl⟩
        exact ⟨a, s, r ≫ g, (Category.assoc _ _ _).symm⟩ }
  let β := α ≫ Functor.whiskerLeft i e.hom
  let γ : i ⋙ coyoneda.obj (op b) ⟶ i ⋙ S.toFunctor :=
    { app := fun a ↦ TypeCat.ofHom (fun f ↦ ⟨β.app a f, a, β.app a f, 𝟙 _,
        Category.comp_id _⟩)
      naturality := by
        intro a a' g
        apply ConcreteCategory.hom_ext
        intro f
        apply Subtype.ext
        change β.app a' (f ≫ i.map g) = β.app a f ≫ i.map g
        exact β.naturality_apply g f }
  let δ := L.descOfIsLeftKanExtension α S.toFunctor γ
  have h : δ ≫ S.ι = e.hom := by
    apply L.hom_ext_of_isLeftKanExtension α
    rw [Functor.whiskerLeft_comp, ← Category.assoc, L.descOfIsLeftKanExtension_fac]
    rfl
  let z := δ.app b (e.inv.app b (𝟙 b))
  have hz : z.val = 𝟙 b := by
    calc
      z.val = e.hom.app b (e.inv.app b (𝟙 b)) :=
        types_congr_hom (NatTrans.congr_app h b) _
      _ = 𝟙 b := (e.app b).inv_hom_id_apply _
  obtain ⟨a, s, r, hsr⟩ := z.property
  exact ⟨a, ⟨⟨s, r, hsr.trans hz⟩⟩⟩

private theorem leftKanExtension_of_retract (i : A ⥤ B) [i.Full] {b : B} {a : A}
    (s : Retract b (i.obj a)) :
    (coyoneda.obj (op b)).IsLeftKanExtension (𝟙 (i ⋙ coyoneda.obj (op b))) := by
  let H := coyoneda.obj (op b)
  let extend (E : Functor.LeftExtension i (i ⋙ H)) : H ⟶ E.right :=
    coyonedaEquiv.symm (E.right.map s.r (E.hom.app a s.i))
  have fac (E : Functor.LeftExtension i (i ⋙ H)) :
      Functor.whiskerLeft i (extend E) = E.hom := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro f
    change E.right.map f (E.right.map s.r (E.hom.app a s.i)) = E.hom.app X f
    rw [← E.right.map_comp_apply]
    let g : a ⟶ X := i.preimage (s.r ≫ f)
    have hg : i.map g = s.r ≫ f := i.map_preimage _
    rw [← hg]
    calc
      _ = E.hom.app X (s.i ≫ i.map g) := (E.hom.naturality_apply g s.i).symm
      _ = E.hom.app X f := by simp [hg]
  let desc (E : Functor.LeftExtension i (i ⋙ H)) :
      Functor.LeftExtension.mk H (𝟙 (i ⋙ H)) ⟶ E :=
    StructuredArrow.homMk (extend E) (by
      change 𝟙 (i ⋙ H) ≫ Functor.whiskerLeft i (extend E) = E.hom
      rw [Category.id_comp, fac])
  refine ⟨⟨IsInitial.ofUniqueHom desc ?_⟩⟩
  intro E m
  apply StructuredArrow.hom_ext
  let τ : H ⟶ E.right := m.right
  change τ = extend E
  apply coyonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hm := StructuredArrow.w m
  change 𝟙 (i ⋙ H) ≫ Functor.whiskerLeft i τ = E.hom at hm
  rw [Category.id_comp] at hm
  have hs : τ.app (i.obj a) s.i = E.hom.app a s.i :=
    types_congr_hom (NatTrans.congr_app hm a) s.i
  rw [← hs, ← map_coyonedaEquiv τ s.i, ← E.right.map_comp_apply, s.retract,
    E.right.map_id_apply]

private theorem rightKanExtension_of_codense (i : A ⥤ B) [i.op.IsDense] (b : B) :
    (coyoneda.obj (op b)).IsRightKanExtension (𝟙 (i ⋙ coyoneda.obj (op b))) := by
  let H := coyoneda.obj (op b)
  let E := Functor.RightExtension.mk H (𝟙 (i ⋙ H))
  have h : E.IsPointwiseRightKanExtension := by
    intro Y
    let D := StructuredArrow.proj Y i ⋙ i
    let c : Cocone D.op :=
      ((Functor.LeftExtension.mk (𝟭 Bᵒᵖ) i.op.rightUnitor.inv).coconeAt (op Y)).whisker
        (structuredArrowOpEquivalence i Y).functor
    have hc : IsColimit c :=
      (i.op.denseAt (op Y)).whiskerEquivalence (structuredArrowOpEquivalence i Y)
    change IsLimit (E.coneAt Y)
    let d : Cone (StructuredArrow.proj Y i ⋙ (i ⋙ H)) := H.mapCone c.unop
    have hd : IsLimit d := isLimitOfPreserves H hc.unop
    refine hd.ofIsoLimit (Cone.ext (Iso.refl _) ?_)
    intro j
    change H.map ((𝟙 _ ≫ j.hom.op).unop) = 𝟙 _ ≫ (H.map j.hom ≫ 𝟙 _)
    simp
  exact h.isRightKanExtension

end OMA.P_mo_369948

open CategoryTheory OMA.P_mo_369948

theorem OMA.solution : type_of% @OMA.S_mo_369948.main := by
  constructor
  · intro A B _ _ i _ _ b L α _
    constructor
    · rintro ⟨e⟩
      exact retract_of_leftKanExtension i b L α e
    · rintro ⟨a, ⟨s⟩⟩
      have := leftKanExtension_of_retract i s
      exact ⟨L.leftKanExtensionUnique α _ (𝟙 _)⟩
  · intro A B _ _ i _ _ _ b R α _
    have := rightKanExtension_of_codense i b
    exact ⟨R.rightKanExtensionUnique α _ (𝟙 _)⟩
