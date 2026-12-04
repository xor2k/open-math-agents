import OMAStatements.S_mo_387210
open OMA.S_mo_387210
open CategoryTheory

universe u v

inductive omaOne : Type (v + 1)
  | point

instance : Category.{v} omaOne.{v} where
  Hom _ _ := PUnit.{v+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

abbrev omaPoint : omaOne.{v} := omaOne.point

def omaEval {A : Type u} [Category.{v} A] (F G : omaOne.{v} ⥤ A) :
    (F ⟶ G) ≃ (F.obj omaPoint ⟶ G.obj omaPoint) where
  toFun t := t.app omaPoint
  invFun f :=
    { app := fun X => by cases X; exact f
      naturality := by
        intro X Y g
        cases X
        cases Y
        have hg : g = 𝟙 omaPoint := by
          change (g : PUnit.{v+1}) = PUnit.unit
          exact @Subsingleton.elim PUnit.{v+1} inferInstance g PUnit.unit
        rw [hg, F.map_id, G.map_id, Category.id_comp, Category.comp_id] }
  left_inv t := by
    apply NatTrans.ext
    funext X
    cases X
    rfl
  right_inv _ := rfl

lemma omaPost {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C}
    (a : (Functor.whiskeringRight omaOne.{v} C D).obj L ⊣
      (Functor.whiskeringRight omaOne.{v} D C).obj R) : Nonempty (L ⊣ R) := by
  let c : C ⥤ omaOne.{v} ⥤ C := Functor.const omaOne.{v}
  let d : D ⥤ omaOne.{v} ⥤ D := Functor.const omaOne.{v}
  let P := (Functor.whiskeringRight omaOne.{v} C D).obj L
  let Q := (Functor.whiskeringRight omaOne.{v} D C).obj R
  let e (X : C) (Y : D) : (L.obj X ⟶ Y) ≃ (X ⟶ R.obj Y) :=
    (omaEval (P.obj (c.obj X)) (d.obj Y)).symm.trans
      ((a.homEquiv (c.obj X) (d.obj Y)).trans (omaEval (c.obj X) (Q.obj (d.obj Y))))
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro X' X Y f g
    let t := (omaEval (c.obj X) (Q.obj (d.obj Y))).symm g
    have hh : (omaEval (c.obj X') (Q.obj (d.obj Y))).symm (f ≫ g) = c.map f ≫ t := by
      apply (omaEval (c.obj X') (Q.obj (d.obj Y))).injective
      rw [Equiv.apply_symm_apply]
      change f ≫ g = f ≫ omaEval (c.obj X) (Q.obj (d.obj Y)) t
      rw [Equiv.apply_symm_apply]
    change ((a.homEquiv (c.obj X') (d.obj Y)).symm
      ((omaEval (c.obj X') (Q.obj (d.obj Y))).symm (f ≫ g))).app omaPoint = _
    rw [hh, a.homEquiv_naturality_left_symm]
    rfl
  · intro X Y Y' f g
    let t := (omaEval (P.obj (c.obj X)) (d.obj Y)).symm f
    have hh : (omaEval (P.obj (c.obj X)) (d.obj Y')).symm (f ≫ g) = t ≫ d.map g := by
      apply (omaEval (P.obj (c.obj X)) (d.obj Y')).injective
      rw [Equiv.apply_symm_apply]
      change f ≫ g = omaEval (P.obj (c.obj X)) (d.obj Y) t ≫ g
      rw [Equiv.apply_symm_apply]
    change ((a.homEquiv (c.obj X) (d.obj Y'))
      ((omaEval (P.obj (c.obj X)) (d.obj Y')).symm (f ≫ g))).app omaPoint = _
    rw [hh, a.homEquiv_naturality_right]
    rfl

lemma omaPre {C D : Type u} [Category.{v} C] [Category.{v} D]
    {L : C ⥤ D} {R : D ⥤ C}
    (a : (Functor.whiskeringLeft D C (Type v)).obj R ⊣
      (Functor.whiskeringLeft C D (Type v)).obj L) : Nonempty (L ⊣ R) := by
  let F := (Functor.whiskeringLeft D C (Type v)).obj R
  let G := (Functor.whiskeringLeft C D (Type v)).obj L
  let P (X : C) : D ⥤ Type v := F.obj (coyoneda.obj (Opposite.op X))
  let Q (X : C) : D ⥤ Type v := coyoneda.obj (Opposite.op (L.obj X))
  let e (X : C) (T : D ⥤ Type v) : (P X ⟶ T) ≃ T.obj (L.obj X) :=
    (a.homEquiv (coyoneda.obj (Opposite.op X)) T).trans coyonedaEquiv
  have enat (X : C) {T U : D ⥤ Type v} (t : P X ⟶ T) (s : T ⟶ U) :
      e X U (t ≫ s) = ConcreteCategory.hom (s.app (L.obj X)) (e X T t) := by
    change coyonedaEquiv (X := X) (F := G.obj U) (a.homEquiv _ _ (t ≫ s)) =
      ConcreteCategory.hom (s.app (L.obj X))
        (coyonedaEquiv (X := X) (F := G.obj T) (a.homEquiv _ _ t))
    rw [a.homEquiv_naturality_right]
    rfl
  let eta (X : C) : (P X).obj (L.obj X) := e X (P X) (𝟙 _)
  let j (X : C) : Q X ⟶ P X := coyonedaEquiv.symm (eta X)
  let i (X : C) : P X ⟶ Q X := (e X (Q X)).symm (𝟙 (L.obj X))
  have hi (X : C) : e X (Q X) (i X) = 𝟙 (L.obj X) :=
    Equiv.apply_symm_apply _ _
  have hj (X : C) : ConcreteCategory.hom ((j X).app (L.obj X)) (𝟙 (L.obj X)) = eta X :=
    Equiv.apply_symm_apply (coyonedaEquiv (X := L.obj X) (F := P X)) _
  have ji (X : C) : j X ≫ i X = 𝟙 (Q X) := by
    apply (coyonedaEquiv (X := L.obj X) (F := Q X)).injective
    simp only [coyonedaEquiv_apply, NatTrans.comp_app, types_comp_apply,
      NatTrans.id_app, hj]
    rw [← enat X (𝟙 (P X)) (i X), Category.id_comp, hi]
    rfl
  have ij (X : C) : i X ≫ j X = 𝟙 (P X) := by
    apply (e X (P X)).injective
    rw [enat, hi, hj]
  have inat {X' X : C} (f : X' ⟶ X) :
      F.map (coyoneda.map f.op) ≫ i X' = i X ≫ coyoneda.map (L.map f).op := by
    apply (e X (Q X')).injective
    rw [enat X (i X) (coyoneda.map (L.map f).op), hi]
    change coyonedaEquiv (X := X) (F := G.obj (Q X'))
      (a.homEquiv _ _ (F.map (coyoneda.map f.op) ≫ i X')) = _
    rw [a.homEquiv_naturality_left, ← coyonedaEquiv_naturality]
    change ConcreteCategory.hom ((G.obj (Q X')).map f) (e X' (Q X') (i X')) = _
    rw [hi]
    change 𝟙 (L.obj X') ≫ L.map f = L.map f ≫ 𝟙 (L.obj X)
    simp
  let h (X : C) (Y : D) : (L.obj X ⟶ Y) ≃ (X ⟶ R.obj Y) :=
    { toFun := fun f => ConcreteCategory.hom ((j X).app Y) f
      invFun := fun g => ConcreteCategory.hom ((i X).app Y) g
      left_inv := by
        intro f
        simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply]
          using congrArg (fun t : (Q X).obj Y ⟶ (Q X).obj Y => ConcreteCategory.hom t f)
            (NatTrans.congr_app (ji X) Y)
      right_inv := by
        intro g
        simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply]
          using congrArg (fun t : (P X).obj Y ⟶ (P X).obj Y => ConcreteCategory.hom t g)
            (NatTrans.congr_app (ij X) Y) }
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := h
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro X' X Y f g
    have H := congrArg (fun t : (P X).obj Y ⟶ (Q X').obj Y => ConcreteCategory.hom t g)
      (NatTrans.congr_app (inat f) Y)
    rw [NatTrans.comp_app, NatTrans.comp_app, types_comp_apply, types_comp_apply] at H
    exact H
  · intro X Y Y' f g
    have H := congrArg (fun t : (Q X).obj Y ⟶ (P X).obj Y' => ConcreteCategory.hom t f)
      ((j X).naturality g)
    rw [types_comp_apply, types_comp_apply] at H
    exact H

theorem OMA.solution : type_of% @OMA.S_mo_387210.main := by
  intro C D _ _ L R
  constructor
  · constructor
    · rintro ⟨a⟩ K _
      exact ⟨a.whiskerRight K⟩
    · intro h
      obtain ⟨a⟩ := h omaOne
      exact omaPost a
  · constructor
    · rintro ⟨a⟩ E _
      exact ⟨a.whiskerLeft E⟩
    · intro h
      obtain ⟨a⟩ := h (Type _)
      exact omaPre a
