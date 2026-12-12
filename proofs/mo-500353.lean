import OMAStatements.S_mo_500353
import Mathlib.Logic.Relation

namespace OMA.S_mo_500353_sol

open OMA.S_mo_500353

noncomputable section

structure Presheaf (C : SmallCat) : Type 1 where
  obj : C.Obj → Type
  map : ∀ {x y : C.Obj}, C.Hom x y → obj y → obj x
  map_id : ∀ (x : C.Obj) (a : obj x), map (C.id x) a = a
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) (a : obj z),
    map (C.comp g f) a = map f (map g a)

structure PresheafHom {C : SmallCat} (P Q : Presheaf C) : Type where
  app : ∀ c : C.Obj, P.obj c → Q.obj c
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y) (a : P.obj y),
    Q.map f (app y a) = app x (P.map f a)

lemma PresheafHom.ext {C : SmallCat} {P Q : Presheaf C} {α β : PresheafHom P Q}
    (h : ∀ c a, α.app c a = β.app c a) : α = β := by
  cases α; cases β; congr; funext c a; exact h c a

lemma nt_ext {C D : Cat} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α; cases β; congr; funext x; exact h x

lemma coc_ext {I : SmallCat} {D : Cat} {F : Diagram I D} {Y : D.Obj}
    {a b : Cocone F Y} (h : ∀ i, a.leg i = b.leg i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

lemma hom_ext {I : SmallCat} {D : Cat} {F : Diagram I D}
    (L : ColimitCocone F) {Y : D.Obj} {f g : D.Hom L.apex Y}
    (h : ∀ i, D.comp f (L.cocone.leg i) = D.comp g (L.cocone.leg i)) : f = g := by
  apply (L.univ Y).symm.injective
  apply coc_ext
  intro i
  have hf := L.univ_leg Y ((L.univ Y).symm f) i
  have hg := L.univ_leg Y ((L.univ Y).symm g) i
  rw [Equiv.apply_symm_apply] at hf hg
  exact hf.symm.trans ((h i).trans hg)

abbrev elements {C : SmallCat} (P : Presheaf C) : SmallCat where
  Obj := Σ c : C.Obj, P.obj c
  Hom p q := { f : C.Hom p.1 q.1 // P.map f q.2 = p.2 }
  id p := ⟨C.id p.1, P.map_id p.1 p.2⟩
  comp g f := ⟨C.comp g.1 f.1, by rw [P.map_comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  assoc h g f := Subtype.ext (C.assoc h.1 g.1 f.1)

structure IndObj (C : SmallCat) : Type 1 where
  p : Presheaf C
  filtered : IsFiltered (elements p)

abbrev elt {C : SmallCat} (P : IndObj C) : FilteredCat :=
  ⟨elements P.p, P.filtered⟩

abbrev indCat (C : SmallCat) : Cat where
  Obj := IndObj C
  Hom P Q := PresheafHom P.p Q.p
  id P := { app := fun _ a => a, naturality := fun _ _ => rfl }
  comp g f :=
    { app := fun c a => g.app c (f.app c a)
      naturality := fun h a => by rw [g.naturality, f.naturality] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev Rel {I : SmallCat} (F : Diagram I typeCat.cat)
    (p q : Σ i : I.Obj, F.obj i) : Prop :=
  ∃ (k : I.Obj) (u : I.Hom p.1 k) (v : I.Hom q.1 k), F.map u p.2 = F.map v q.2

lemma rel_trans {I : FilteredCat} {F : Diagram I.cat typeCat.cat}
    {p q r : Σ i : I.cat.Obj, F.obj i}
    (hpq : Rel F p q) (hqr : Rel F q r) : Rel F p r := by
  rcases hpq with ⟨i, u, v, h⟩
  rcases hqr with ⟨j, s, t, e⟩
  rcases I.filtered.2.1 i j with ⟨k, ⟨a⟩, ⟨b⟩⟩
  rcases I.filtered.2.2 (I.cat.comp a v) (I.cat.comp b s) with ⟨l, w, hw⟩
  refine ⟨l, I.cat.comp w (I.cat.comp a u), I.cat.comp w (I.cat.comp b t), ?_⟩
  have h₁ : F.map (I.cat.comp w (I.cat.comp a u)) p.2 =
        F.map (I.cat.comp w (I.cat.comp a v)) q.2 := by
    simp only [F.map_comp]
    exact congrArg (fun x => F.map w (F.map a x)) h
  have h₂ : F.map (I.cat.comp w (I.cat.comp b s)) q.2 =
      F.map (I.cat.comp w (I.cat.comp b t)) r.2 := by
    simp only [F.map_comp]
    exact congrArg (fun x => F.map w (F.map b x)) e
  exact h₁.trans ((congrArg (fun f => F.map f q.2) hw).trans h₂)

lemma rel_exact {I : FilteredCat} {F : Diagram I.cat typeCat.cat}
    {p q : Σ i : I.cat.Obj, F.obj i}
    (h : Quot.mk (Rel F) p = Quot.mk (Rel F) q) : Rel F p q := by
  have e : Relation.EqvGen (Rel F) p q := Quot.eqvGen_exact h
  clear h
  induction e with
  | rel _ _ e => exact e
  | refl x => exact ⟨x.1, I.cat.id x.1, I.cat.id x.1, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨k, u, v, h⟩ := ih
    exact ⟨k, v, u, h.symm⟩
  | trans _ _ _ _ _ h₁ h₂ => exact rel_trans h₁ h₂

abbrev evalDiagram {C : SmallCat} {I : SmallCat} (G : Diagram I (indCat C)) (c : C.Obj) :
    Diagram I typeCat.cat where
  obj i := (G.obj i).p.obj c
  map f a := (G.map f).app c a
  map_id i := by rw [G.map_id]; rfl
  map_comp g f := by rw [G.map_comp]; rfl

lemma stage {C : SmallCat} {I : SmallCat} (G : Diagram I (indCat C)) {c : C.Obj}
    {i j : I.Obj} (u : I.Hom i j) (a : (G.obj i).p.obj c) :
    Quot.mk (Rel (evalDiagram G c)) ⟨j, (G.map u).app c a⟩ = Quot.mk _ ⟨i, a⟩ := by
  refine Quot.sound ⟨j, I.id j, u, ?_⟩
  change (G.map (I.id j)).app c ((G.map u).app c a) = _
  rw [G.map_id]

abbrev colimP {C : SmallCat} (I : FilteredCat) (G : Diagram I.cat (indCat C)) :
    Presheaf C where
  obj c := Quot (Rel (evalDiagram G c))
  map {x y} f := Quot.lift (fun p => Quot.mk _ ⟨p.1, (G.obj p.1).p.map f p.2⟩)
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
      refine Quot.sound ⟨k, u, v, ?_⟩
      change (G.map u).app x ((G.obj i).p.map f a) =
        (G.map v).app x ((G.obj j).p.map f b)
      exact ((G.map u).naturality f a).symm.trans
        ((congrArg ((G.obj k).p.map f) h).trans ((G.map v).naturality f b)))
  map_id x q := by
    induction q using Quot.ind with
    | _ p => exact congrArg (fun a => Quot.mk (Rel (evalDiagram G x)) ⟨p.1, a⟩) ((G.obj p.1).p.map_id x p.2)
  map_comp {x y z} g f q := by
    induction q using Quot.ind with
    | _ p => exact congrArg (fun a => Quot.mk (Rel (evalDiagram G x)) ⟨p.1, a⟩) ((G.obj p.1).p.map_comp g f p.2)

lemma colimFiltered {C : SmallCat} (I : FilteredCat) (G : Diagram I.cat (indCat C)) :
    IsFiltered (elements (colimP I G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases I.filtered.1 with ⟨i⟩
    rcases (G.obj i).filtered.1 with ⟨c, a⟩
    exact ⟨⟨c, Quot.mk _ ⟨i, a⟩⟩⟩
  · rintro ⟨c, q⟩ ⟨d, r⟩
    induction q using Quot.ind with
    | _ p =>
      induction r using Quot.ind with
      | _ p' =>
        rcases p with ⟨i, a⟩
        rcases p' with ⟨j, b⟩
        rcases I.filtered.2.1 i j with ⟨k, ⟨u⟩, ⟨v⟩⟩
        rcases (G.obj k).filtered.2.1 ⟨c, (G.map u).app c a⟩ ⟨d, (G.map v).app d b⟩ with
          ⟨⟨e, z⟩, ⟨f, hf⟩, ⟨g, hg⟩⟩
        refine ⟨⟨e, Quot.mk _ ⟨k, z⟩⟩, ⟨⟨f, ?_⟩⟩, ⟨⟨g, ?_⟩⟩⟩
        · exact (congrArg (fun t => Quot.mk (Rel (evalDiagram G c)) ⟨k, t⟩) hf).trans
            (stage G u a)
        · exact (congrArg (fun t => Quot.mk (Rel (evalDiagram G d)) ⟨k, t⟩) hg).trans
            (stage G v b)
  · rintro ⟨c, q⟩ ⟨d, r⟩ ⟨f, hf⟩ ⟨g, hg⟩
    induction r using Quot.ind with
    | _ p =>
      rcases p with ⟨i, a⟩
      have hq : Quot.mk (Rel (evalDiagram G c)) ⟨i, (G.obj i).p.map f a⟩ =
          Quot.mk (Rel (evalDiagram G c)) ⟨i, (G.obj i).p.map g a⟩ := hf.trans hg.symm
      rcases rel_exact hq with ⟨j, u, v, e⟩
      rcases I.filtered.2.2 u v with ⟨k, w, hw⟩
      let s := I.cat.comp w u
      let b := (G.map s).app d a
      have eq : (G.obj k).p.map f b = (G.obj k).p.map g b := calc
        _ = (G.map s).app c ((G.obj i).p.map f a) := (G.map s).naturality f a
        _ = (G.map w).app c ((G.map u).app c ((G.obj i).p.map f a)) := by
          unfold s
          rw [G.map_comp]
        _ = (G.map w).app c ((G.map v).app c ((G.obj i).p.map g a)) :=
          congrArg ((G.map w).app c) e
        _ = (G.map (I.cat.comp w v)).app c ((G.obj i).p.map g a) := by
          rw [G.map_comp]
        _ = (G.map s).app c ((G.obj i).p.map g a) :=
          congrArg (fun t => (G.map t).app c ((G.obj i).p.map g a)) hw.symm
        _ = _ := ((G.map s).naturality g a).symm
      rcases (G.obj k).filtered.2.2
          (i := ⟨c, (G.obj k).p.map f b⟩) (j := ⟨d, b⟩) ⟨f, rfl⟩ ⟨g, eq.symm⟩ with
        ⟨⟨e, z⟩, ⟨t, ht⟩, he⟩
      refine ⟨⟨e, Quot.mk _ ⟨k, z⟩⟩, ⟨t, ?_⟩, ?_⟩
      · exact (congrArg (fun x => Quot.mk (Rel (evalDiagram G d)) ⟨k, x⟩) ht).trans (stage G s a)
      · apply Subtype.ext
        have h := congrArg Subtype.val he
        exact h

abbrev ind (C : SmallCat) : FilteredCocompleteCat where
  cat := indCat C
  colim I G :=
    { apex := ⟨colimP I G, colimFiltered I G⟩
      cocone :=
        { leg := fun i => ⟨fun _ a => Quot.mk _ ⟨i, a⟩, fun _ _ => rfl⟩
          compat := fun f => PresheafHom.ext (fun _ a => stage G f a) }
      univ := fun Y =>
        { toFun := fun c =>
            { app := fun d => Quot.lift (fun p => (c.leg p.1).app d p.2)
                (by
                  rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
                  have hu := congrArg (fun α : PresheafHom (G.obj i).p Y.p => α.app d a)
                    (c.compat u)
                  have hv := congrArg (fun α : PresheafHom (G.obj j).p Y.p => α.app d b)
                    (c.compat v)
                  exact hu.symm.trans ((congrArg ((c.leg k).app d) h).trans hv))
              naturality := fun f q => by
                induction q using Quot.ind with
                | _ p => exact (c.leg p.1).naturality f p.2 }
          invFun := fun g =>
            { leg := fun i =>
                ⟨fun d a => g.app d (Quot.mk _ ⟨i, a⟩),
                  fun f a => g.naturality f (Quot.mk _ ⟨i, a⟩)⟩
              compat := fun f => PresheafHom.ext (fun d a => congrArg (g.app d) (stage G f a)) }
          left_inv := fun c => coc_ext (fun _ => PresheafHom.ext (fun _ _ => rfl))
          right_inv := fun g => PresheafHom.ext (fun d q => by
            induction q using Quot.ind with
            | _ p => rfl) }
      univ_leg := fun _ _ _ => rfl }

abbrev rep (C : SmallCat) (c : C.Obj) : Presheaf C where
  obj d := C.Hom d c
  map f g := C.comp g f
  map_id _ _ := C.comp_id _
  map_comp _ _ _ := C.assoc _ _ _

lemma repFiltered (C : SmallCat) (c : C.Obj) : IsFiltered (elements (rep C c)) := by
  refine ⟨⟨⟨c, C.id c⟩⟩, ?_, ?_⟩
  · rintro ⟨d, f⟩ ⟨e, g⟩
    exact ⟨⟨c, C.id c⟩, ⟨⟨f, C.id_comp f⟩⟩, ⟨⟨g, C.id_comp g⟩⟩⟩
  · rintro ⟨d, f⟩ ⟨e, g⟩ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨⟨c, C.id c⟩, ⟨g, C.id_comp g⟩, Subtype.ext (hu.trans hv.symm)⟩

abbrev lifted (C : SmallCat) : Cat where
  Obj := ULift.{1, 0} C.Obj
  Hom x y := C.Hom x.down y.down
  id x := C.id x.down
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc h g f := C.assoc h g f

abbrev yon (C : SmallCat) : Functor (lifted C) (indCat C) where
  obj c := ⟨rep C c.down, repFiltered C c.down⟩
  map f := ⟨fun _ g => C.comp f g, fun h g => (C.assoc f g h).symm⟩
  map_id _ := PresheafHom.ext (fun _ _ => C.id_comp _)
  map_comp _ _ := PresheafHom.ext (fun _ _ => (C.assoc _ _ _).symm)

abbrev mapped {I : SmallCat} {C D : Cat} (F : Functor C D) (G : Diagram I C) :
    Diagram I D where
  obj i := F.obj (G.obj i)
  map f := F.map (G.map f)
  map_id i := by rw [G.map_id, F.map_id]
  map_comp g f := by rw [G.map_comp, F.map_comp]

abbrev composed {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

abbrev diagram {C : SmallCat} (P : IndObj C) : Diagram (elt P).cat (lifted C) where
  obj p := ⟨p.1⟩
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev imageColim {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (P : IndObj C) :
    ColimitCocone (mapped F (diagram P)) :=
  D.colim (elt P) (mapped F (diagram P))

abbrev leg {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (P : IndObj C) (c : C.Obj) (a : P.p.obj c) :
    D.cat.Hom (F.obj ⟨c⟩) (imageColim F P).apex :=
  (imageColim F P).cocone.leg ⟨c, a⟩

lemma leg_compat {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (P : IndObj C)
    {c d : C.Obj} (f : C.Hom c d) (a : P.p.obj d) :
    D.cat.comp (leg F P d a) (F.map f) = leg F P c (P.p.map f a) :=
  (imageColim F P).cocone.compat
    (i := ⟨c, P.p.map f a⟩) (j := ⟨d, a⟩) ⟨f, rfl⟩

abbrev lanMap {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) {P Q : IndObj C} (α : PresheafHom P.p Q.p) :
    D.cat.Hom (imageColim F P).apex (imageColim F Q).apex :=
  (imageColim F P).univ _ {
    leg := fun p => leg F Q p.1 (α.app p.1 p.2)
    compat := fun {p q} f => by
      change D.cat.comp (leg F Q q.1 (α.app q.1 q.2)) (F.map f.1) =
        leg F Q p.1 (α.app p.1 p.2)
      rw [leg_compat, α.naturality, f.2] }

lemma lanMap_leg {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) {P Q : IndObj C} (α : PresheafHom P.p Q.p)
    (c : C.Obj) (a : P.p.obj c) :
    D.cat.comp (lanMap F (P := P) (Q := Q) α) (leg F P c a) = leg F Q c (α.app c a) :=
  (imageColim F P).univ_leg _ _ ⟨c, a⟩

abbrev lanFunctor {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) : Functor (indCat C) D.cat where
  obj P := (imageColim F P).apex
  map α := lanMap F α
  map_id P := by
    apply hom_ext (imageColim F P)
    intro ⟨c, a⟩
    change D.cat.comp (lanMap F (P := P) (Q := P) ((indCat C).id P)) (leg F P c a) =
      D.cat.comp (D.cat.id _) (leg F P c a)
    rw [lanMap_leg, D.cat.id_comp]
  map_comp {P Q R} β α := by
    apply hom_ext (imageColim F P)
    intro ⟨c, a⟩
    change D.cat.comp (lanMap F (P := P) (Q := R) ((indCat C).comp β α)) (leg F P c a) =
      D.cat.comp (D.cat.comp (lanMap F (P := Q) (Q := R) β)
        (lanMap F (P := P) (Q := Q) α)) (leg F P c a)
    rw [lanMap_leg, ← D.cat.assoc, lanMap_leg, lanMap_leg]

abbrev comparison {C D : FilteredCocompleteCat} (F : Functor C.cat D.cat)
    (I : FilteredCat) (G : Diagram I.cat C.cat) :
    D.cat.Hom (D.colim I (mapped F G)).apex (F.obj (C.colim I G).apex) :=
  (D.colim I (mapped F G)).univ _ {
    leg := fun i => F.map ((C.colim I G).cocone.leg i)
    compat := fun f => by rw [← F.map_comp, (C.colim I G).cocone.compat f] }

lemma comparison_leg {C D : FilteredCocompleteCat} (F : Functor C.cat D.cat)
    (I : FilteredCat) (G : Diagram I.cat C.cat) (i : I.cat.Obj) :
    D.cat.comp (comparison F I G) ((D.colim I (mapped F G)).cocone.leg i) =
      F.map ((C.colim I G).cocone.leg i) :=
  (D.colim I (mapped F G)).univ_leg _ _ i

abbrev lanTarget {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (I : FilteredCat) (G : Diagram I.cat (indCat C)) :=
  D.colim I (mapped (lanFunctor F) G)

abbrev liftedLeg {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (I : FilteredCat) (G : Diagram I.cat (indCat C))
    (c : C.Obj) : (colimP I G).obj c → D.cat.Hom (F.obj ⟨c⟩) (lanTarget F I G).apex :=
  Quot.lift (fun p => D.cat.comp ((lanTarget F I G).cocone.leg p.1) (leg F (G.obj p.1) c p.2))
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
      change (G.map u).app c a = (G.map v).app c b at h
      have hu := (lanTarget F I G).cocone.compat u
      have hv := (lanTarget F I G).cocone.compat v
      change D.cat.comp ((lanTarget F I G).cocone.leg k)
        (lanMap F (P := G.obj i) (Q := G.obj k) (G.map u)) = _ at hu
      change D.cat.comp ((lanTarget F I G).cocone.leg k)
        (lanMap F (P := G.obj j) (Q := G.obj k) (G.map v)) = _ at hv
      change D.cat.comp ((lanTarget F I G).cocone.leg i) (leg F (G.obj i) c a) =
        D.cat.comp ((lanTarget F I G).cocone.leg j) (leg F (G.obj j) c b)
      rw [← hu, ← hv, ← D.cat.assoc, ← D.cat.assoc, lanMap_leg, lanMap_leg, h])

abbrev lanInverse {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (I : FilteredCat) (G : Diagram I.cat (indCat C)) :
    D.cat.Hom (imageColim F ((ind C).colim I G).apex).apex (lanTarget F I G).apex :=
  (imageColim F ((ind C).colim I G).apex).univ _ {
    leg := fun p => liftedLeg F I G p.1 p.2
    compat := fun {p q} f => by
      rcases p with ⟨c, p⟩
      rcases q with ⟨d, q⟩
      rcases f with ⟨f, hf⟩
      change D.cat.comp (liftedLeg F I G d q) (F.map f) = liftedLeg F I G c p
      change (colimP I G).map f q = p at hf
      rw [← hf]
      induction q using Quot.ind with
      | _ r =>
        rcases r with ⟨i, a⟩
        change D.cat.comp (D.cat.comp ((lanTarget F I G).cocone.leg i)
          (leg F (G.obj i) d a)) (F.map f) = _
        rw [← D.cat.assoc, leg_compat] }

lemma lanInverse_leg {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) (I : FilteredCat) (G : Diagram I.cat (indCat C))
    (c : C.Obj) (a : (colimP I G).obj c) :
    D.cat.comp (lanInverse F I G) (leg F ((ind C).colim I G).apex c a) =
      liftedLeg F I G c a :=
  (imageColim F ((ind C).colim I G).apex).univ_leg _ _ ⟨c, a⟩

def lanPreserves {C : SmallCat} {D : FilteredCocompleteCat}
    (F : Functor (lifted C) D.cat) :
    PreservesFilteredColimit (C := ind C) (D := D) (lanFunctor F) where
  inv := lanInverse F
  hom_inv I G := by
    apply hom_ext (lanTarget F I G)
    intro i
    change D.cat.comp (D.cat.comp (lanInverse F I G)
      (comparison (C := ind C) (D := D) (lanFunctor F) I G))
      ((lanTarget F I G).cocone.leg i) =
      D.cat.comp (D.cat.id (lanTarget F I G).apex) ((lanTarget F I G).cocone.leg i)
    rw [← D.cat.assoc, comparison_leg, D.cat.id_comp]
    apply hom_ext (imageColim F (G.obj i))
    intro ⟨c, a⟩
    change D.cat.comp (D.cat.comp (lanInverse F I G)
      (lanMap F (P := G.obj i) (Q := ((ind C).colim I G).apex)
        (((ind C).colim I G).cocone.leg i))) (leg F (G.obj i) c a) = _
    rw [← D.cat.assoc, lanMap_leg, lanInverse_leg]
  inv_hom I G := by
    apply hom_ext (imageColim F ((ind C).colim I G).apex)
    intro ⟨c, q⟩
    change D.cat.comp (D.cat.comp (comparison (C := ind C) (D := D)
      (lanFunctor F) I G) (lanInverse F I G)) (leg F ((ind C).colim I G).apex c q) = _
    rw [← D.cat.assoc, lanInverse_leg, D.cat.id_comp]
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨i, a⟩
      change D.cat.comp (comparison (C := ind C) (D := D) (lanFunctor F) I G)
        (D.cat.comp ((lanTarget F I G).cocone.leg i) (leg F (G.obj i) c a)) = _
      rw [D.cat.assoc, comparison_leg]
      exact lanMap_leg F (P := G.obj i) (Q := ((ind C).colim I G).apex)
        (((ind C).colim I G).cocone.leg i) c a

abbrev lan {C : SmallCat} (D : FilteredCocompleteCat) (F : Functor (lifted C) D.cat) :
    FilteredFunctor (ind C) D :=
  ⟨lanFunctor F, lanPreserves F⟩

abbrev repHom {C : SmallCat} (P : IndObj C) (c : C.Obj) (a : P.p.obj c) :
    PresheafHom (rep C c) P.p :=
  ⟨fun _ f => P.p.map f a, fun h f => (P.p.map_comp f h a).symm⟩

lemma repHom_eta {C : SmallCat} {P : IndObj C} {c : C.Obj} (α : PresheafHom (rep C c) P.p) :
    repHom P c (α.app c (C.id c)) = α := by
  apply PresheafHom.ext
  intro d f
  change P.p.map f (α.app c (C.id c)) = α.app d f
  exact (α.naturality f (C.id c)).trans (congrArg (α.app d) (C.id_comp f))

lemma repHom_pre {C : SmallCat} (P : IndObj C) {c d : C.Obj} (f : C.Hom c d) (a : P.p.obj d) :
    (indCat C).comp (x := (yon C).obj ⟨c⟩) (y := (yon C).obj ⟨d⟩) (z := P)
      (repHom P d a) ((yon C).map f) = repHom P c (P.p.map f a) :=
  PresheafHom.ext (fun _ g => P.p.map_comp f g a)

lemma repHom_post {C : SmallCat} {P Q : IndObj C} (α : PresheafHom P.p Q.p)
    (c : C.Obj) (a : P.p.obj c) :
    (indCat C).comp (x := (yon C).obj ⟨c⟩) (y := P) (z := Q)
      α (repHom P c a) = repHom Q c (α.app c a) :=
  PresheafHom.ext (fun _ f => (α.naturality f a).symm)

abbrev unitApp {C : SmallCat} {D : FilteredCocompleteCat} (F : Functor (lifted C) D.cat)
    (c : (lifted C).Obj) : D.cat.Hom (F.obj c) ((lanFunctor F).obj ((yon C).obj c)) :=
  leg F ((yon C).obj c) c.down (C.id c.down)

abbrev unitNat {C : SmallCat} {D : FilteredCocompleteCat} (F : Functor (lifted C) D.cat) :
    NatTrans F (composed (lanFunctor F) (yon C)) where
  app := unitApp F
  naturality {c d} f := by
    change D.cat.comp (lanMap F (P := (yon C).obj c) (Q := (yon C).obj d)
      ((yon C).map f)) (leg F ((yon C).obj c) c.down (C.id c.down)) =
      D.cat.comp (leg F ((yon C).obj d) d.down (C.id d.down)) (F.map f)
    rw [lanMap_leg, leg_compat]
    change leg F ((yon C).obj d) c.down (C.comp f (C.id c.down)) =
      leg F ((yon C).obj d) c.down (C.comp (C.id d.down) f)
    rw [C.comp_id, C.id_comp]

def extendNat {C : SmallCat} {D : FilteredCocompleteCat} {F : Functor (lifted C) D.cat}
    {H : Functor (indCat C) D.cat} (θ : NatTrans F (composed H (yon C))) :
    NatTrans (lanFunctor F) H where
  app P := (imageColim F P).univ _ {
    leg := fun p => D.cat.comp (H.map (x := (yon C).obj ⟨p.1⟩) (repHom P p.1 p.2)) (θ.app ⟨p.1⟩)
    compat := fun {p q} f => by
      change D.cat.comp (D.cat.comp (H.map (x := (yon C).obj ⟨q.1⟩) (repHom P q.1 q.2))
        (θ.app ⟨q.1⟩)) (F.map (x := ⟨p.1⟩) (y := ⟨q.1⟩) f.val) = _
      rw [← D.cat.assoc, ← θ.naturality]
      change D.cat.comp (H.map (x := (yon C).obj ⟨q.1⟩) (repHom P q.1 q.2))
        (D.cat.comp (H.map ((yon C).map (x := ⟨p.1⟩) (y := ⟨q.1⟩) f.val)) (θ.app ⟨p.1⟩)) = _
      rw [D.cat.assoc, ← H.map_comp, repHom_pre, f.property] }
  naturality {P Q} α := by
    apply hom_ext (imageColim F P)
    intro ⟨c, a⟩
    rw [← D.cat.assoc, ← D.cat.assoc, (imageColim F P).univ_leg]
    change D.cat.comp (H.map α)
        (D.cat.comp (H.map (x := (yon C).obj ⟨c⟩) (repHom P c a)) (θ.app ⟨c⟩)) =
      D.cat.comp ((imageColim F Q).univ _ _) (D.cat.comp
        (lanMap F (P := P) (Q := Q) α) (leg F P c a))
    rw [D.cat.assoc, ← H.map_comp, repHom_post, lanMap_leg, (imageColim F Q).univ_leg]

lemma extend_leg {C : SmallCat} {D : FilteredCocompleteCat} {F : Functor (lifted C) D.cat}
    {H : Functor (indCat C) D.cat} (θ : NatTrans F (composed H (yon C)))
    (P : IndObj C) (c : C.Obj) (a : P.p.obj c) :
    D.cat.comp ((extendNat θ).app P) (leg F P c a) =
      D.cat.comp (H.map (x := (yon C).obj ⟨c⟩) (repHom P c a)) (θ.app ⟨c⟩) :=
  (imageColim F P).univ_leg _ _ ⟨c, a⟩

def restrictNat {C : SmallCat} {D : FilteredCocompleteCat} {F : Functor (lifted C) D.cat}
    {H : Functor (indCat C) D.cat} (η : NatTrans (lanFunctor F) H) :
    NatTrans F (composed H (yon C)) where
  app c := D.cat.comp (η.app ((yon C).obj c)) (unitApp F c)
  naturality {c d} f := by
    change D.cat.comp (H.map ((yon C).map f))
      (D.cat.comp (η.app ((yon C).obj c)) (unitApp F c)) = _
    rw [D.cat.assoc, η.naturality, ← D.cat.assoc, (unitNat F).naturality, D.cat.assoc]

def adj {C : SmallCat} {D : FilteredCocompleteCat} (F : Functor (lifted C) D.cat)
    (H : Functor (indCat C) D.cat) :
    NatTrans (lanFunctor F) H ≃ NatTrans F (composed H (yon C)) where
  toFun := restrictNat
  invFun := extendNat
  left_inv η := by
    apply nt_ext
    intro P
    apply hom_ext (imageColim F P)
    intro ⟨c, a⟩
    change D.cat.comp ((extendNat (restrictNat η)).app P) (leg F P c a) =
      D.cat.comp (η.app P) (leg F P c a)
    rw [extend_leg]
    change D.cat.comp (H.map (x := (yon C).obj ⟨c⟩) (repHom P c a))
      (D.cat.comp (η.app ((yon C).obj ⟨c⟩)) (leg F ((yon C).obj ⟨c⟩) c (C.id c))) = _
    rw [D.cat.assoc, η.naturality, ← D.cat.assoc]
    change D.cat.comp (η.app P) (D.cat.comp (lanMap F (P := (yon C).obj ⟨c⟩) (Q := P)
      (repHom P c a)) (leg F ((yon C).obj ⟨c⟩) c (C.id c))) = _
    rw [lanMap_leg]
    change D.cat.comp (η.app P) (leg F P c (P.p.map (C.id c) a)) = _
    rw [P.p.map_id]
  right_inv θ := by
    apply nt_ext
    intro c
    change D.cat.comp ((extendNat θ).app ((yon C).obj c))
      (leg F ((yon C).obj c) c.down (C.id c.down)) = θ.app c
    have h : repHom ((yon C).obj c) c.down (C.id c.down) = (indCat C).id ((yon C).obj c) :=
      PresheafHom.ext (fun _ f => C.id_comp f)
    rw [extend_leg, h, H.map_id, D.cat.id_comp]

def isoOfInverse {A B : Cat} {F G : Functor A B} (α : NatTrans F G)
    (β : ∀ x, B.Hom (G.obj x) (F.obj x))
    (h₁ : ∀ x, B.comp (β x) (α.app x) = B.id _)
    (h₂ : ∀ x, B.comp (α.app x) (β x) = B.id _) : FunctorIso F G where
  hom := α
  inv := {
    app := β
    naturality := fun {x y} f => by
      calc
        B.comp (F.map f) (β x) = B.comp (B.id _) (B.comp (F.map f) (β x)) :=
          (B.id_comp _).symm
        _ = B.comp (B.comp (β y) (α.app y)) (B.comp (F.map f) (β x)) := by rw [h₁ y]
        _ = B.comp (β y) (B.comp (B.comp (α.app y) (F.map f)) (β x)) := by
          rw [← B.assoc, B.assoc (α.app y)]
        _ = B.comp (β y) (B.comp (G.map f) (B.comp (α.app x) (β x))) := by
          rw [← α.naturality, ← B.assoc (G.map f)]
        _ = B.comp (β y) (G.map f) := by rw [h₂, B.comp_id] }
  hom_inv := h₁
  inv_hom := h₂

abbrev unitInverse {C : SmallCat} {D : FilteredCocompleteCat} (F : Functor (lifted C) D.cat)
    (c : (lifted C).Obj) : D.cat.Hom ((lanFunctor F).obj ((yon C).obj c)) (F.obj c) :=
  (imageColim F ((yon C).obj c)).univ _ {
    leg := fun p => F.map (x := ⟨p.1⟩) p.2
    compat := fun {p q} f => by
      change D.cat.comp (F.map (x := ⟨q.1⟩) q.2)
        (F.map (x := ⟨p.1⟩) (y := ⟨q.1⟩) f.val) = F.map (x := ⟨p.1⟩) p.2
      rw [← F.map_comp]
      exact congrArg (fun t => F.map (x := ⟨p.1⟩) (y := c) t) f.property }

def unitIso {C : SmallCat} {D : FilteredCocompleteCat} (F : Functor (lifted C) D.cat) :
    FunctorIso (composed (lanFunctor F) (yon C)) F := by
  let e := isoOfInverse (unitNat F) (unitInverse F) (by
    intro c
    change D.cat.comp (unitInverse F c) (leg F ((yon C).obj c) c.down (C.id c.down)) = _
    rw [(imageColim F ((yon C).obj c)).univ_leg]
    exact F.map_id c) (by
    intro c
    apply hom_ext (imageColim F ((yon C).obj c))
    intro ⟨d, f⟩
    change D.cat.comp (D.cat.comp (unitApp F c) (unitInverse F c))
        (leg F ((yon C).obj c) d f) = _
    rw [← D.cat.assoc, (imageColim F ((yon C).obj c)).univ_leg, D.cat.id_comp]
    exact (imageColim F ((yon C).obj c)).cocone.compat
      (i := ⟨d, f⟩) (j := ⟨c.down, C.id c.down⟩) ⟨f, C.id_comp f⟩)
  exact ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

abbrev presentation {C : SmallCat} (P : IndObj C) :=
  (ind C).colim (elt P) (mapped (yon C) (diagram P))

abbrev realize {C : SmallCat} (P : IndObj C) :
    (indCat C).Hom (presentation P).apex P :=
  (presentation P).univ _ {
    leg := fun p => repHom P p.1 p.2
    compat := fun {p q} f =>
      (repHom_pre P f.val q.2).trans (congrArg (repHom P p.1) f.property) }

abbrev present {C : SmallCat} (P : IndObj C) :
    (indCat C).Hom P (presentation P).apex where
  app d a := Quot.mk _ ⟨⟨d, a⟩, C.id d⟩
  naturality {d e} f a := by
    change Quot.mk (Rel (evalDiagram (mapped (yon C) (diagram P)) d))
      ⟨⟨e, a⟩, C.comp (C.id e) f⟩ = Quot.mk _ ⟨⟨d, P.p.map f a⟩, C.id d⟩
    exact Quot.sound ⟨⟨e, a⟩, (elements P.p).id ⟨e, a⟩, ⟨f, rfl⟩, by
      change C.comp (C.id e) (C.comp (C.id e) f) = C.comp f (C.id d)
      rw [C.id_comp, C.id_comp, C.comp_id]⟩

lemma realize_present {C : SmallCat} (P : IndObj C) :
    (indCat C).comp (x := P) (y := (presentation P).apex) (z := P)
      (realize P) (present P) = (indCat C).id P :=
  PresheafHom.ext (fun d a => P.p.map_id d a)

lemma present_realize {C : SmallCat} (P : IndObj C) :
    (indCat C).comp (x := (presentation P).apex) (y := P) (z := (presentation P).apex)
      (present P) (realize P) = (indCat C).id (presentation P).apex := by
  apply PresheafHom.ext
  intro d q
  induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨r, f⟩
    exact Quot.sound ⟨r, ⟨f, rfl⟩, (elements P.p).id r, by
      change C.comp f (C.id d) = C.comp (C.id r.1) f
      rw [C.comp_id, C.id_comp]⟩

abbrev counitNat {C : SmallCat} {D : FilteredCocompleteCat}
    (H : Functor (indCat C) D.cat) : NatTrans (lanFunctor (composed H (yon C))) H :=
  extendNat (F := composed H (yon C)) (H := H) {
    app := fun x => D.cat.id _
    naturality := fun f => by rw [D.cat.comp_id, D.cat.id_comp] }

lemma counit_factor {C : SmallCat} {D : FilteredCocompleteCat}
    (H : Functor (indCat C) D.cat) (P : IndObj C) :
    (counitNat H).app P = D.cat.comp (H.map (realize P))
      (comparison (C := ind C) (D := D) H (elt P) (mapped (yon C) (diagram P))) := by
  apply hom_ext (imageColim (composed H (yon C)) P)
  intro ⟨c, a⟩
  let F := composed H (yon C)
  let Y := mapped (yon C) (diagram P)
  change D.cat.comp ((counitNat H).app P) (leg F P c a) =
    D.cat.comp (D.cat.comp (H.map (realize P)) (comparison (C := ind C) (D := D) H (elt P) Y))
      ((D.colim (elt P) (mapped H Y)).cocone.leg ⟨c, a⟩)
  rw [← D.cat.assoc, comparison_leg, ← H.map_comp]
  have h := (presentation P).univ_leg P
    { leg := fun p => repHom P p.1 p.2
      compat := fun {p q} f =>
        (repHom_pre P f.val q.2).trans (congrArg (repHom P p.1) f.property) } ⟨c, a⟩
  change (indCat C).comp (x := (yon C).obj ⟨c⟩) (y := (presentation P).apex) (z := P)
    (realize P) ((presentation P).cocone.leg ⟨c, a⟩) = repHom P c a at h
  rw [h]
  exact (extend_leg (F := F) (H := H) _ P c a).trans (D.cat.comp_id _)

def counitIso {C : SmallCat} {D : FilteredCocompleteCat} (H : FilteredFunctor (ind C) D) :
    FunctorIso (lanFunctor (composed H.toFunctor (yon C))) H.toFunctor := by
  let F := H.toFunctor
  let Y := fun P : IndObj C => mapped (yon C) (diagram P)
  let cmp := fun P => comparison (C := ind C) (D := D) F (elt P) (Y P)
  let inv : ∀ P : IndObj C, D.cat.Hom (F.obj (presentation P).apex)
      (imageColim (composed F (yon C)) P).apex :=
    fun P => H.preserves.inv (elt P) (Y P)
  have h₁ : ∀ P, D.cat.comp (inv P) (cmp P) = D.cat.id _ :=
    fun P => H.preserves.hom_inv (elt P) (Y P)
  have h₂ : ∀ P, D.cat.comp (cmp P) (inv P) = D.cat.id _ :=
    fun P => H.preserves.inv_hom (elt P) (Y P)
  refine isoOfInverse (counitNat F) (fun P => D.cat.comp (inv P) (F.map (present P))) ?_ ?_
  · intro P
    rw [counit_factor]
    change D.cat.comp (D.cat.comp (inv P) (F.map (present P)))
      (D.cat.comp (F.map (realize P)) (cmp P)) = _
    rw [← D.cat.assoc, D.cat.assoc (F.map (present P)), ← F.map_comp,
      present_realize, F.map_id, D.cat.id_comp, h₁]
  · intro P
    rw [counit_factor]
    change D.cat.comp (D.cat.comp (F.map (realize P)) (cmp P))
      (D.cat.comp (inv P) (F.map (present P))) = _
    rw [← D.cat.assoc, D.cat.assoc (cmp P), h₂, D.cat.id_comp, ← F.map_comp,
      realize_present, F.map_id]

abbrev homFunctor (C : SmallCat) (c : C.Obj) : Functor (indCat C) typeCat.cat where
  obj P := PresheafHom (rep C c) P.p
  map α β := (indCat C).comp (x := (yon C).obj ⟨c⟩) α β
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev compactLift {C : SmallCat} (c : C.Obj) (I : FilteredCat)
    (G : Diagram I.cat (indCat C)) :
    (colimP I G).obj c → (typeCat.colim I (mapped (homFunctor C c) G)).apex :=
  Quot.lift (fun p => Quot.mk (Rel (mapped (homFunctor C c) G)) ⟨p.1, repHom (G.obj p.1) c p.2⟩)
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩
      refine Quot.sound ⟨k, u, v, ?_⟩
      change ((indCat C).comp (x := (yon C).obj ⟨c⟩) (y := G.obj i) (z := G.obj k)
        (G.map u) (repHom (G.obj i) c a)) =
        ((indCat C).comp (x := (yon C).obj ⟨c⟩) (y := G.obj j) (z := G.obj k)
          (G.map v) (repHom (G.obj j) c b))
      exact (repHom_post (G.map u) c a).trans
        ((congrArg (repHom (G.obj k) c) h).trans (repHom_post (G.map v) c b).symm))

abbrev compactInverse {C : SmallCat} (c : C.Obj) (I : FilteredCat)
    (G : Diagram I.cat (indCat C)) :
    typeCat.cat.Hom ((homFunctor C c).obj ((ind C).colim I G).apex)
      (typeCat.colim I (mapped (homFunctor C c) G)).apex := fun α =>
  compactLift c I G (α.app c (C.id c))

lemma compact (C : SmallCat) (c : C.Obj) : IsCompact (ind C) ((yon C).obj ⟨c⟩) := by
  let F := homFunctor C c
  suffices Nonempty (PreservesFilteredColimit (C := ind C) (D := typeCat) F) from this
  refine ⟨⟨compactInverse c, ?_, ?_⟩⟩
  · intro I G
    funext q
    change compactInverse c I G (comparison (C := ind C) (D := typeCat) F I G q) = q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨i, α⟩
      change Quot.mk (Rel (mapped F G)) ⟨i, repHom (G.obj i) c (α.app c (C.id c))⟩ =
        Quot.mk _ ⟨i, α⟩
      exact congrArg (fun β => Quot.mk (Rel (mapped F G)) ⟨i, β⟩) (repHom_eta α)
  · intro I G
    funext α
    change comparison (C := ind C) (D := typeCat) F I G (compactInverse c I G α) = α
    have e := repHom_eta (P := ((ind C).colim I G).apex) (c := c) α
    change repHom ((ind C).colim I G).apex c (α.app c (C.id c)) = α at e
    refine Eq.trans ?_ e
    apply PresheafHom.ext
    intro d f
    change (comparison (C := ind C) (D := typeCat) F I G
      (compactLift c I G (α.app c (C.id c)))).app d f =
      (colimP I G).map f (α.app c (C.id c))
    generalize α.app c (C.id c) = q
    induction q using Quot.ind with
    | _ p => rfl

lemma support_max (Q : Nat → Prop) :
    ∀ N : Nat, (∃ i, i ≤ N ∧ Q i) → ∃ m, m ≤ N ∧ Q m ∧ ∀ j, j ≤ N → Q j → j ≤ m := by
  intro N
  induction N with
  | zero =>
    rintro ⟨i, hi, h⟩
    have e := Nat.eq_zero_of_le_zero hi
    subst i
    exact ⟨0, Nat.le_refl 0, h, fun _ hj _ => hj⟩
  | succ N ih =>
    rintro ⟨i, hi, h⟩
    by_cases hN : Q (N + 1)
    · exact ⟨N + 1, Nat.le_refl _, hN, fun _ hj _ => hj⟩
    · have hlt : i < N + 1 := Nat.lt_of_le_of_ne hi (fun e => hN (by simpa only [e] using h))
      rcases ih ⟨i, Nat.le_of_lt_succ hlt, h⟩ with ⟨m, hm, hQ, hmax⟩
      refine ⟨m, Nat.le_succ_of_le hm, hQ, fun j hj hJ => ?_⟩
      exact hmax j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj (fun e => hN (by simpa only [e] using hJ)))) hJ

abbrev finite (n : Nat) : SmallCat where
  Obj := Fin (n + 1)
  Hom i j := PLift (i.val ≤ j.val)
  id i := ⟨Nat.le_refl i.val⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev naturals : SmallCat where
  Obj := Nat
  Hom i j := PLift (i ≤ j)
  id i := ⟨Nat.le_refl i⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma chain_unique {n : Nat} (P : IndObj (finite n)) (k : Fin (n + 1))
    (a b : P.p.obj k) : a = b := by
  rcases P.filtered.2.1 ⟨k, a⟩ ⟨k, b⟩ with ⟨⟨m, c⟩, ⟨u⟩, ⟨v⟩⟩
  have huv : u.val = v.val := congrArg PLift.up (show u.val.down = v.val.down from rfl)
  exact u.property.symm.trans ((congrArg (fun f => P.p.map f c) huv).trans v.property)

lemma chain_max {n : Nat} (P : IndObj (finite n)) :
    ∃ m : Fin (n + 1), Nonempty (P.p.obj m) ∧ ∀ k : Fin (n + 1), Nonempty (P.p.obj k) → k.val ≤ m.val := by
  let Q : Nat → Prop := fun i => ∃ h : i < n + 1, Nonempty (P.p.obj ⟨i, h⟩)
  rcases P.filtered.1 with ⟨k, a⟩
  have hex : ∃ i, i ≤ n ∧ Q i := ⟨k.val, Nat.le_of_lt_succ k.isLt, k.isLt, ⟨a⟩⟩
  rcases support_max Q n hex with ⟨m, _, ⟨hm, hQ⟩, hmax⟩
  exact ⟨⟨m, hm⟩, hQ, fun j hj => hmax j.val (Nat.le_of_lt_succ j.isLt) ⟨j.isLt, hj⟩⟩

lemma finite_equiv (n : Nat) :
    Nonempty (CatEquiv (lifted (finite n)) (indCat (finite n))) := by
  let C := finite n
  let m := fun P : IndObj C => Classical.choose (chain_max P)
  have hn : ∀ P : IndObj C, Nonempty (P.p.obj (m P)) :=
    fun P => (Classical.choose_spec (chain_max P)).1
  have hm : ∀ (P : IndObj C) (k : Fin (n + 1)), Nonempty (P.p.obj k) → k.val ≤ (m P).val :=
    fun P => (Classical.choose_spec (chain_max P)).2
  let back : Functor (indCat C) (lifted C) :=
    { obj := fun P => ⟨m P⟩
      map := fun {P Q} α => ⟨hm Q (m P) ⟨α.app (m P) (Classical.choice (hn P))⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hrep (k : C.Obj) : m ((yon C).obj ⟨k⟩) = k := by
    have h := hm ((yon C).obj ⟨k⟩) k ⟨C.id k⟩
    rcases hn ((yon C).obj ⟨k⟩) with ⟨g⟩
    exact Fin.ext (Nat.le_antisymm g.down h)
  refine ⟨⟨yon C, back, ?_, ?_⟩⟩
  · exact {
      hom := ⟨fun x => ⟨Nat.le_of_eq (congrArg Fin.val (hrep x.down))⟩, fun _ => rfl⟩
      inv := ⟨fun x => ⟨Nat.le_of_eq (congrArg Fin.val (hrep x.down)).symm⟩, fun _ => rfl⟩
      hom_inv := fun _ => rfl
      inv_hom := fun _ => rfl }
  · exact {
      hom := {
        app := fun P => repHom P (m P) (Classical.choice (hn P))
        naturality := fun {P Q} _ => PresheafHom.ext (fun k _ => chain_unique Q k _ _) }
      inv := {
        app := fun P => ⟨fun k a => ⟨hm P k ⟨a⟩⟩, fun _ _ => rfl⟩
        naturality := fun _ => PresheafHom.ext (fun _ _ => rfl) }
      hom_inv := fun _ => PresheafHom.ext (fun _ _ => rfl)
      inv_hom := fun P => PresheafHom.ext (fun k _ => chain_unique P k _ _) }

lemma nat_no_terminal : ¬ HasTerminal (lifted naturals) := by
  rintro ⟨t, h⟩
  rcases (h ⟨t.down + 1⟩).1 with ⟨f⟩
  exact Nat.not_succ_le_self t.down f.down

lemma nat_ind_terminal : HasTerminal (indCat naturals) := by
  let P : Presheaf naturals := ⟨fun _ => PUnit, fun _ _ => PUnit.unit, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hf : IsFiltered (elements P) := by
    refine ⟨⟨⟨0, PUnit.unit⟩⟩, ?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩
      exact ⟨⟨max i j, PUnit.unit⟩, ⟨⟨⟨Nat.le_max_left i j⟩, rfl⟩⟩, ⟨⟨⟨Nat.le_max_right i j⟩, rfl⟩⟩⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ u v
      exact ⟨⟨j, PUnit.unit⟩, ⟨naturals.id j, rfl⟩, rfl⟩
  exact ⟨⟨P, hf⟩, fun _ =>
    ⟨⟨⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩⟩, fun _ _ => PresheafHom.ext (fun _ _ => rfl)⟩⟩

end
end OMA.S_mo_500353_sol

theorem OMA.solution : type_of% @OMA.S_mo_500353.main := by
  open OMA.S_mo_500353_sol in
  exact ⟨ind, yon, fun C D =>
    ⟨lan D, fun F H => ⟨adj F H⟩, fun F => ⟨unitIso F⟩, fun H => ⟨counitIso H⟩⟩,
    compact, finite_equiv, nat_no_terminal, nat_ind_terminal⟩
