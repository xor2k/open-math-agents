import OMAStatements.S_mo_507988
import Mathlib

open CategoryTheory OMA.S_mo_507988

private noncomputable def evalGen {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : ∀ {X Y : C}, (X ⟶ Y) → Prop} (F : C ⥤ D)
    (hW : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∀ {X Y : C}, LocGen C W X Y → (F.obj X ⟶ F.obj Y)
  | _, _, .fwd f => F.map f
  | _, _, .bwd w hw => @inv _ _ _ _ (F.map w) (hW w hw)

private noncomputable def evalPath {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : ∀ {X Y : C}, (X ⟶ Y) → Prop} (F : C ⥤ D)
    (hW : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∀ {X Y : C}, LocPath C W X Y → (F.obj X ⟶ F.obj Y)
  | _, _, .nil X => 𝟙 (F.obj X)
  | _, _, .cons e p => evalGen F hW e ≫ evalPath F hW p

private lemma evalPath_append {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : ∀ {X Y : C}, (X ⟶ Y) → Prop} (F : C ⥤ D)
    (hW : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∀ {X Y Z : C} (p : LocPath C W X Y) (q : LocPath C W Y Z),
      evalPath F hW (p.append q) = evalPath F hW p ≫ evalPath F hW q
  | _, _, _, .nil _, q => (Category.id_comp _).symm
  | _, _, _, .cons e p, q => by
    change evalGen F hW e ≫ evalPath F hW (p.append q) =
      (evalGen F hW e ≫ evalPath F hW p) ≫ evalPath F hW q
    rw [evalPath_append F hW p q, Category.assoc]

private lemma evalPath_rel {C D : Type u} [Category.{u} C] [Category.{u} D]
    {W : ∀ {X Y : C}, (X ⟶ Y) → Prop} (F : C ⥤ D)
    (hW : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w))
    {X Y : C} {p q : LocPath C W X Y} (h : LocRel C W p q) :
    evalPath F hW p = evalPath F hW q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons_congr e _ ih =>
    change evalGen F hW e ≫ evalPath F hW _ = evalGen F hW e ≫ evalPath F hW _
    rw [ih]
  | append_congr_left r _ ih =>
    rw [evalPath_append, evalPath_append, ih]
  | map_id X =>
    change F.map (𝟙 X) ≫ 𝟙 (F.obj X) = 𝟙 (F.obj X)
    simp
  | map_comp f g =>
    change F.map (f ≫ g) ≫ 𝟙 _ = F.map f ≫ F.map g ≫ 𝟙 _
    simp
  | fwd_bwd w hw =>
    letI : IsIso (F.map w) := hW w hw
    change F.map w ≫ inv (F.map w) ≫ 𝟙 _ = 𝟙 _
    simp
  | bwd_fwd w hw =>
    letI : IsIso (F.map w) := hW w hw
    change inv (F.map w) ≫ F.map w ≫ 𝟙 _ = 𝟙 _
    simp

private lemma loc_univ (C : Type u) [Category.{u} C] (W : ∀ {X Y : C}, (X ⟶ Y) → Prop)
    (D : Type u) [Category.{u} D] (F : C ⥤ D)
    (hW : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∃! Fbar : Loc C W ⥤ D, locFun C W ⋙ Fbar = F := by
  let Fbar : Loc C W ⥤ D :=
    { obj := fun X => F.obj (Loc.val X)
      map := Quotient.lift (evalPath F hW) (fun _ _ h => evalPath_rel F hW h)
      map_id := fun X => rfl
      map_comp := fun f g => by
        induction f using Quotient.inductionOn with | h p =>
        induction g using Quotient.inductionOn with | h q =>
        exact evalPath_append F hW p q }
  have hcomp : locFun C W ⋙ Fbar = F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => ?_)
    change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
    simp
  refine ⟨Fbar, hcomp, ?_⟩
  intro E hE
  have hobj : ∀ X : C, E.obj (Loc.mk X) = F.obj X := fun X =>
    congrArg (fun K : C ⥤ D => K.obj X) hE
  let mkM : ∀ {A B : C}, LocPath C W A B → (Loc.mk A ⟶ Loc.mk B) :=
    fun p => Quotient.mk (locSetoid C W _ _) p
  have hgen : ∀ {X Y : C} (e : LocGen C W X Y),
      eqToHom (hobj X).symm ≫ E.map (mkM (.cons e (.nil Y))) ≫ eqToHom (hobj Y) =
      evalGen F hW e := by
    intro X Y e
    cases e with
    | fwd f =>
      have hf := Functor.congr_hom hE f
      change E.map (mkM (.cons (.fwd f) (.nil Y))) =
        eqToHom (hobj X) ≫ F.map f ≫ eqToHom (hobj Y).symm at hf
      rw [hf]; simp [evalGen]
    | bwd w hw =>
      have hwE := Functor.congr_hom hE w
      change E.map (mkM (.cons (.fwd w) (.nil X))) =
        eqToHom (hobj Y) ≫ F.map w ≫ eqToHom (hobj X).symm at hwE
      letI : IsIso (F.map w) := hW w hw
      have hmul : (eqToHom (hobj X).symm ≫ E.map (mkM (.cons (.bwd w hw) (.nil Y))) ≫
          eqToHom (hobj Y)) ≫ F.map w = 𝟙 (F.obj X) := by
        calc (eqToHom (hobj X).symm ≫ E.map (mkM (.cons (.bwd w hw) (.nil Y))) ≫
                eqToHom (hobj Y)) ≫ F.map w
            = eqToHom (hobj X).symm ≫
                E.map (mkM (.cons (.bwd w hw) (.nil Y))) ≫
                (eqToHom (hobj Y) ≫ F.map w ≫ eqToHom (hobj X).symm) ≫
                eqToHom (hobj X) := by simp [Category.assoc]
          _ = eqToHom (hobj X).symm ≫
                (E.map (mkM (.cons (.bwd w hw) (.nil Y))) ≫
                  E.map (mkM (.cons (.fwd w) (.nil X)))) ≫ eqToHom (hobj X) := by
                rw [← hwE]; simp only [Category.assoc]
          _ = eqToHom (hobj X).symm ≫
                E.map (mkM (.cons (.bwd w hw) (.nil Y)) ≫ mkM (.cons (.fwd w) (.nil X))) ≫
                eqToHom (hobj X) := by rw [← E.map_comp]
          _ = eqToHom (hobj X).symm ≫ E.map (𝟙 (Loc.mk X)) ≫ eqToHom (hobj X) := by
                have hb : mkM (.cons (.bwd w hw) (.nil Y)) ≫ mkM (.cons (.fwd w) (.nil X)) =
                    𝟙 (Loc.mk X) := Quotient.sound (LocRel.bwd_fwd w hw)
                rw [hb]
          _ = 𝟙 (F.obj X) := by simp
      calc eqToHom (hobj X).symm ≫ E.map (mkM (.cons (.bwd w hw) (.nil Y))) ≫ eqToHom (hobj Y)
          = ((eqToHom (hobj X).symm ≫ E.map (mkM (.cons (.bwd w hw) (.nil Y))) ≫
              eqToHom (hobj Y)) ≫ F.map w) ≫ inv (F.map w) := by simp [Category.assoc]
        _ = 𝟙 (F.obj X) ≫ inv (F.map w) := by rw [hmul]
        _ = inv (F.map w) := Category.id_comp _
  have hpath : ∀ {X Y : C} (p : LocPath C W X Y),
      eqToHom (hobj X).symm ≫ E.map (mkM p) ≫ eqToHom (hobj Y) = evalPath F hW p := by
    intro X Y p
    induction p with
    | nil X =>
      change eqToHom (hobj X).symm ≫ E.map (𝟙 (Loc.mk X)) ≫ eqToHom (hobj X) = 𝟙 (F.obj X)
      simp
    | @cons X Y Z e p ih =>
      have hcons : mkM (.cons e p) = mkM (.cons e (.nil Y)) ≫ mkM p := rfl
      rw [hcons, E.map_comp]
      calc eqToHom (hobj X).symm ≫
            (E.map (mkM (.cons e (.nil Y))) ≫ E.map (mkM p)) ≫
            eqToHom (hobj Z)
          = (eqToHom (hobj X).symm ≫ E.map (mkM (.cons e (.nil Y))) ≫ eqToHom (hobj Y)) ≫
            (eqToHom (hobj Y).symm ≫ E.map (mkM p) ≫ eqToHom (hobj Z)) := by
            simp [Category.assoc]
        _ = evalGen F hW e ≫ evalPath F hW p := by rw [hgen e, ih]
  refine CategoryTheory.Functor.ext hobj (fun X Y f => ?_)
  induction f using Quotient.inductionOn with | h p =>
  have hp : eqToHom (hobj (Loc.val X)).symm ≫ E.map (mkM p) ≫ eqToHom (hobj (Loc.val Y)) =
      evalPath F hW p := hpath p
  have hc1 : E.map (mkM p) = eqToHom (hobj (Loc.val X)) ≫ (eqToHom (hobj (Loc.val X)).symm ≫
      E.map (mkM p) ≫ eqToHom (hobj (Loc.val Y))) ≫ eqToHom (hobj (Loc.val Y)).symm := by
    simp [Category.assoc]
  exact hc1.trans (by rw [hp]; rfl)

theorem OMA.solution : type_of% @OMA.S_mo_507988.main := by
  refine ⟨?_, ?_⟩
  · intro C _ W
    have hinv : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso ((locFun C W).map w) := fun w hw =>
      ⟨⟨Quotient.mk _ (.cons (.bwd w hw) (.nil _)),
        Quotient.sound (.fwd_bwd w hw),
        Quotient.sound (.bwd_fwd w hw)⟩⟩
    refine ⟨hinv, loc_univ C W, ?_⟩
    intro L _ q hqW hqU
    rcases loc_univ C W L q hqW with ⟨G, hG, _⟩
    rcases hqU (Loc C W) (locFun C W) hinv with ⟨H, hH, _⟩
    have hGH : G ⋙ H = 𝟭 (Loc C W) := by
      apply (loc_univ C W (Loc C W) (locFun C W) hinv).unique
      · rw [← Functor.assoc, hG, hH]
      · exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)
    have hHG : H ⋙ G = 𝟭 L := by
      apply (hqU L q hqW).unique
      · rw [← Functor.assoc, hH, hG]
      · exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by simp)
    exact ⟨G, H, hG, hH, hGH, hHG⟩
  · -- BoolIdem localization is thin
    let C := SingleObj BoolIdem.{0}
    letI : Category C := SingleObj.category BoolIdem.{0}
    let s : C := SingleObj.star BoolIdem.{0}
    let W : ∀ {X Y : C}, (X ⟶ Y) → Prop := fun _ => True
    let e : (s ⟶ s) := (⟨false⟩ : BoolIdem.{0})
    let hloc := locFun C W
    have he_iso : IsIso (hloc.map e) :=
      ⟨⟨Quotient.mk _ (LocPath.cons (LocGen.bwd e trivial) (LocPath.nil _)),
        Quotient.sound (LocRel.fwd_bwd e trivial),
        Quotient.sound (LocRel.bwd_fwd e trivial)⟩⟩
    have he_idem : hloc.map e ≫ hloc.map e = hloc.map e := by
      rw [← hloc.map_comp]
      congr 1
    have he_one : hloc.map e = 𝟙 (Loc.mk s) := by
      letI : IsIso (hloc.map e) := he_iso
      calc hloc.map e = (hloc.map e ≫ hloc.map e) ≫ inv (hloc.map e) := by simp [Category.assoc]
        _ = hloc.map e ≫ inv (hloc.map e) := by rw [he_idem]
        _ = 𝟙 _ := IsIso.hom_inv_id _
    have hgen_one : ∀ {X Y : C} (a : LocGen C W X Y),
        (Quotient.mk (locSetoid C W X Y) (LocPath.cons a (LocPath.nil Y)) : Loc.mk X ⟶ Loc.mk Y) =
        @eqToHom (Loc C W) _ (Loc.mk X) (Loc.mk Y) (congrArg Loc.mk (Subsingleton.elim X Y)) := by
      intro X Y a
      have hX : X = s := Subsingleton.elim X s
      have hY : Y = s := Subsingleton.elim Y s
      subst hX; subst hY
      cases a with
      | fwd f =>
        show hloc.map f = 𝟙 (Loc.mk s)
        cases hf : f.down with
        | true =>
          have : f = 𝟙 s := ULift.ext _ _ hf
          rw [this]; exact hloc.map_id s
        | false =>
          have : f = e := ULift.ext _ _ hf
          rw [this, he_one]
      | bwd w hw =>
        have hw1 : hloc.map w = 𝟙 (Loc.mk s) := by
          cases hf : w.down with
          | true =>
            have : w = 𝟙 s := ULift.ext _ _ hf
            rw [this]; exact hloc.map_id s
          | false =>
            have : w = e := ULift.ext _ _ hf
            rw [this, he_one]
        let m : Loc.mk s ⟶ Loc.mk s :=
          Quotient.mk (locSetoid C W s s) (LocPath.cons (LocGen.bwd w hw) (LocPath.nil s))
        have hmul : m ≫ hloc.map w = 𝟙 (Loc.mk s) :=
          Quotient.sound (LocRel.bwd_fwd w hw)
        exact (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) hw1.symm).trans hmul)
    have hp_one : ∀ {A B : C} (p : LocPath C W A B),
        (Quotient.mk (locSetoid C W A B) p : Loc.mk A ⟶ Loc.mk B) =
        @eqToHom (Loc C W) _ (Loc.mk A) (Loc.mk B) (congrArg Loc.mk (Subsingleton.elim A B)) := by
      intro A B p
      induction p with
      | nil A => rfl
      | @cons A B D a p ih =>
        have hA : A = s := Subsingleton.elim A s
        have hB : B = s := Subsingleton.elim B s
        have hD : D = s := Subsingleton.elim D s
        subst hA; subst hB; subst hD
        have hcons : @Eq (Loc.mk s ⟶ Loc.mk s)
            (Quotient.mk (locSetoid C W s s) (LocPath.cons a p))
            ((Quotient.mk (locSetoid C W s s) (LocPath.cons a (LocPath.nil s)) : Loc.mk s ⟶ Loc.mk s) ≫
              (Quotient.mk (locSetoid C W s s) p : Loc.mk s ⟶ Loc.mk s)) := rfl
        rw [hcons, hgen_one a, ih]
        simp only [eqToHom_refl]
        exact Category.id_comp _
    intro X Y f g
    cases X; cases Y
    induction f using Quotient.inductionOn with | h p =>
    induction g using Quotient.inductionOn with | h q =>
    exact (hp_one p).trans (hp_one q).symm
