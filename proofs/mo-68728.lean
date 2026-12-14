import OMAStatements.S_mo_68728

open OMA.S_mo_68728
namespace SliceProof
universe u

theorem castH {A : Type u} {P : A → A → Type u} {x y z w : A}
    (p : x = z) (q : y = w) (a : P x y) : HEq (castEq p q a) a := by
  cases p
  cases q
  rfl

def mul : Option Bool → Option Bool → Option Bool
  | none, f => f
  | some b, _ => some b

def rel (x y : Option Bool) := x = y ∨ x = some false ∧ y = some true

theorem transRel {x y z : Option Bool} (b : rel y z) (a : rel x y) : rel x z := by
  rcases a with rfl | ⟨rfl, rfl⟩
  · exact b
  rcases b with rfl | ⟨h, _⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · cases h

theorem mulRel {x y z w : Option Bool} (b : rel x y) (a : rel z w) :
    rel (mul x z) (mul y w) := by
  rcases b with rfl | ⟨rfl, rfl⟩
  · cases x
    · exact a
    · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

def exampleCat : Strict2Cat.{0} where
  Obj := Unit
  Hom _ _ := Option Bool
  TwoCell x y := PLift (rel x y)
  str :=
    { id1 := fun _ => none
      comp1 := mul
      id1_comp1 := fun _ => rfl
      comp1_id1 := fun f => by cases f <;> rfl
      comp1_assoc := fun h _ _ => by cases h <;> rfl
      id2 := fun _ => ⟨Or.inl rfl⟩
      vcomp := fun b a => ⟨transRel b.down a.down⟩
      hcomp := fun b a => ⟨mulRel b.down a.down⟩
      id2_vcomp := by intros; apply Subsingleton.elim
      vcomp_id2 := by intros; apply Subsingleton.elim
      vcomp_assoc := by intros; apply Subsingleton.elim
      hcomp_id2 := by intros; apply Subsingleton.elim
      interchange := by intros; apply Subsingleton.elim
      hcomp_id1_left := by intros; apply Subsingleton.elim
      hcomp_id1_right := by intros; apply Subsingleton.elim
      hcomp_assoc := by intros; apply Subsingleton.elim }

variable {C : Strict2Cat.{u}} {c : C.Obj}
variable {X Y Z W : LaxSliceObj C c}

theorem homEq {f g : LaxSliceHom C c X Y} (p : f.map = g.map)
    (q : HEq f.cell g.cell) : f = g := by
  cases f
  cases g
  cases p
  cases q
  rfl

theorem twoEq {f g : LaxSliceHom C c X Y} {a b : LaxSliceTwoCell C c f g}
    (p : a.two = b.two) : a = b := by
  cases a
  cases b
  cases p
  rfl

section
variable {A B D : C.Obj} {f g h k : C.Hom A B}

theorem vp (b : C.TwoCell g h) (a : C.TwoCell f g) (p : h = k) :
    HEq (C.str.vcomp (castEq rfl p b) a) (C.str.vcomp b a) := by
  cases p
  rfl

theorem vb {l : C.Hom A B} (b : C.TwoCell g h) (a : C.TwoCell f g)
    (p : g = k) (q : h = l) :
    HEq (C.str.vcomp (castEq p q b) (castEq rfl p a)) (C.str.vcomp b a) := by
  cases p
  cases q
  rfl

theorem hp {i j l : C.Hom B D} (b : C.TwoCell i j) (a : C.TwoCell f g) (p : j = l) :
    HEq (C.str.hcomp (castEq rfl p b) a) (C.str.hcomp b a) := by
  cases p
  rfl

theorem rightV (a : C.TwoCell f g) :
    HEq (C.str.vcomp (C.str.hcomp a (C.str.id2 (C.str.id1 A)))
      (castEq rfl (C.str.comp1_id1 f).symm (C.str.id2 f))) a := by
  have t : C.str.hcomp a (C.str.id2 (C.str.id1 A)) =
      castEq (C.str.comp1_id1 f).symm (C.str.comp1_id1 g).symm a :=
    eq_of_heq (((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right a))).trans
      (castH _ _ _).symm)
  rw [t]
  exact (vb _ _ _ _).trans (heq_of_eq (C.str.vcomp_id2 a))
end

theorem leftUnit (a : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceId1 C c Y) a = a := by
  apply homEq (C.str.id1_comp1 a.map)
  dsimp only [laxSliceComp1, laxSliceId1]
  apply HEq.trans (vp _ _ _)
  have t : C.str.hcomp (castEq rfl (C.str.comp1_id1 Y.arrow).symm (C.str.id2 Y.arrow))
      (C.str.id2 a.map) =
      castEq rfl (congrArg (fun z => C.str.comp1 z a.map) (C.str.comp1_id1 Y.arrow)).symm
        (C.str.id2 (C.str.comp1 Y.arrow a.map)) :=
    eq_of_heq ((hp _ _ _).trans ((heq_of_eq (C.str.hcomp_id2 _ _)).trans (castH _ _ _).symm))
  rw [t]
  exact (vp _ _ _).trans (heq_of_eq (C.str.id2_vcomp _))

theorem rightUnit (a : LaxSliceHom C c X Y) :
    laxSliceComp1 C c a (laxSliceId1 C c X) = a := by
  apply homEq (C.str.comp1_id1 a.map)
  exact (vp _ _ _).trans (rightV a.cell)

theorem vc {A B : C.Obj} {f g h g' h' : C.Hom A B}
    {b : C.TwoCell g h} {a : C.TwoCell f g}
    {b' : C.TwoCell g' h'} {a' : C.TwoCell f g'}
    (p : g = g') (q : h = h') (t : HEq b b') (s : HEq a a') :
    HEq (C.str.vcomp b a) (C.str.vcomp b' a') := by
  cases p
  cases q
  cases t
  cases s
  rfl

theorem assoc (w : LaxSliceHom C c Z W) (v : LaxSliceHom C c Y Z)
    (u : LaxSliceHom C c X Y) :
    laxSliceComp1 C c (laxSliceComp1 C c w v) u =
      laxSliceComp1 C c w (laxSliceComp1 C c v u) := by
  apply homEq (C.str.comp1_assoc w.map v.map u.map)
  dsimp only [laxSliceComp1]
  apply HEq.trans (vp _ _ _)
  have dist {i j k : C.Hom Y.dom c} (b : C.TwoCell j k) (a : C.TwoCell i j) :
      C.str.hcomp (C.str.vcomp b a) (C.str.id2 u.map) =
        C.str.vcomp (C.str.hcomp b (C.str.id2 u.map)) (C.str.hcomp a (C.str.id2 u.map)) := by
    exact (congrArg (C.str.hcomp (C.str.vcomp b a))
      (C.str.id2_vcomp (C.str.id2 u.map)).symm).trans (C.str.interchange _ _ _ _)
  rw [dist, C.str.vcomp_assoc]
  apply vc (C.str.comp1_assoc Z.arrow v.map u.map)
    ((C.str.comp1_assoc W.arrow (C.str.comp1 w.map v.map) u.map).trans
      (congrArg (C.str.comp1 W.arrow) (C.str.comp1_assoc w.map v.map u.map)))
  · apply HEq.trans (hp _ _ _)
    apply HEq.trans (castH _ _ _).symm
    apply HEq.trans (heq_of_eq (C.str.hcomp_assoc w.cell (C.str.id2 v.map) (C.str.id2 u.map)))
    rw [C.str.hcomp_id2]
    exact (castH _ _ _).symm
  · exact (vp _ _ _).symm

theorem horizontal {v v' : LaxSliceHom C c Y Z} {u u' : LaxSliceHom C c X Y}
    (b : LaxSliceTwoCell C c v v') (a : LaxSliceTwoCell C c u u') :
    C.str.vcomp (C.str.hcomp (C.str.id2 Z.arrow) (C.str.hcomp b.two a.two))
      (laxSliceComp1 C c v u).cell = (laxSliceComp1 C c v' u').cell := by
  dsimp only [laxSliceComp1]
  rw [← C.str.vcomp_assoc, ← C.str.hcomp_assoc]
  rw [← a.coh, ← C.str.vcomp_assoc]
  apply congrArg (fun t => C.str.vcomp t u.cell)
  apply eq_of_heq
  apply HEq.trans (vb _ _ _ _)
  apply HEq.trans _ (vp _ _ _).symm
  rw [← C.str.interchange, b.coh, C.str.vcomp_id2, ← C.str.interchange,
    C.str.vcomp_id2, C.str.id2_vcomp]

theorem slCast {f g h k : LaxSliceHom C c X Y} (p : f = h) (q : g = k)
    (a : LaxSliceTwoCell C c f g) : HEq (castEq p q a).two a.two := by
  cases p
  cases q
  rfl

def slice (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2CatStruct (LaxSliceObj C c) (LaxSliceHom C c) (LaxSliceTwoCell C c) where
  id1 := laxSliceId1 C c
  comp1 := laxSliceComp1 C c
  id1_comp1 := leftUnit
  comp1_id1 := rightUnit
  comp1_assoc := assoc
  id2 f := ⟨C.str.id2 f.map, by rw [C.str.hcomp_id2, C.str.id2_vcomp]⟩
  vcomp {x y f g h} b a := ⟨C.str.vcomp b.two a.two, by
    have e := C.str.interchange (C.str.id2 y.arrow) (C.str.id2 y.arrow) b.two a.two
    rw [C.str.id2_vcomp] at e
    rw [e, C.str.vcomp_assoc, a.coh, b.coh]⟩
  hcomp b a := ⟨C.str.hcomp b.two a.two, horizontal b a⟩
  id2_vcomp a := twoEq (C.str.id2_vcomp a.two)
  vcomp_id2 a := twoEq (C.str.vcomp_id2 a.two)
  vcomp_assoc d b a := twoEq (C.str.vcomp_assoc d.two b.two a.two)
  hcomp_id2 g f := twoEq (C.str.hcomp_id2 g.map f.map)
  interchange d b a t := twoEq (C.str.interchange d.two b.two a.two t.two)
  hcomp_id1_left a := twoEq (eq_of_heq ((slCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_left a.two)))))
  hcomp_id1_right a := twoEq (eq_of_heq ((slCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right a.two)))))
  hcomp_assoc d b a := twoEq (eq_of_heq ((slCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_assoc d.two b.two a.two)))))

abbrev S (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Cat :=
  ⟨_, _, _, slice C c⟩

variable {T : Strict2Cat.{u}}

def forget (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Functor (S C c) C where
  mapObj x := x.dom
  mapHom f := f.map
  mapTwo a := a.two
  map_id1 _ := rfl
  map_comp1 _ _ := rfl
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := rfl

theorem cellH {f g : LaxSliceHom C c X Y} (p : f = g) : HEq f.cell g.cell := by
  cases p
  rfl

def extract (K : Strict2Functor T (S C c)) :
    (F : Strict2Functor T C) × LaxCone T C c F :=
  ⟨comp2Functor (forget C c) K, {
    leg := fun x => (K.mapObj x).arrow
    cell := fun f => (K.mapHom f).cell
    cell_id1 := fun x => eq_of_heq ((castH _ _ _).trans
      ((cellH (K.map_id1 x)).trans (castH rfl (C.str.comp1_id1 (K.mapObj x).arrow).symm (C.str.id2 (K.mapObj x).arrow))))
    cell_comp1 := fun g f => eq_of_heq ((castH _ _ _).trans (cellH (K.map_comp1 g f)))
    cell_two := fun a => (K.mapTwo a).coh }⟩

def liftCone (P : (F : Strict2Functor T C) × LaxCone T C c F) :
    Strict2Functor T (S C c) where
  mapObj x := ⟨P.1.mapObj x, P.2.leg x⟩
  mapHom f := ⟨P.1.mapHom f, P.2.cell f⟩
  map_id1 x := homEq (P.1.map_id1 x) ((castH _ _ _).symm.trans
    ((heq_of_eq (P.2.cell_id1 x)).trans (castH rfl (C.str.comp1_id1 (P.2.leg x)).symm (C.str.id2 (P.2.leg x))).symm))
  map_comp1 g f := homEq (P.1.map_comp1 g f) ((castH _ _ _).symm.trans
    (heq_of_eq (P.2.cell_comp1 g f)))
  mapTwo a := ⟨P.1.mapTwo a, P.2.cell_two a⟩
  map_id2 f := twoEq (P.1.map_id2 f)
  map_vcomp b a := twoEq (P.1.map_vcomp b a)
  map_hcomp b a := twoEq (eq_of_heq ((slCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (P.1.map_hcomp b a)))))

theorem discreteEq (h : IsLocallyDiscrete C) {f g : LaxSliceHom C c X Y}
    (p : f.map = g.map) : f = g := by
  cases f
  cases g
  cases p
  exact homEq rfl (heq_of_eq (h.2 _ _))

def strictify (h : IsLocallyDiscrete C) (f : LaxSliceHom C c X Y) :
    StrictSliceHom C c X Y := ⟨f.map, (h.1 f.cell).symm⟩

def relax (f : StrictSliceHom C c X Y) : LaxSliceHom C c X Y :=
  ⟨f.map, castEq rfl f.comm.symm (C.str.id2 X.arrow)⟩

abbrev O (C : Strict2Cat.{u}) (c : C.Obj) :=
  LaxCommaObj (id2Functor C) (const2Functor unit2Cat C c)
abbrev H (C : Strict2Cat.{u}) (c : C.Obj) :=
  LaxCommaHom (id2Functor C) (const2Functor unit2Cat C c)

def down (x : O C c) : LaxSliceObj C c := ⟨x.left, x.hom⟩
def up (x : LaxSliceObj C c) : O C c := ⟨x.dom, PUnit.unit, x.arrow⟩

variable {x y z : O C c}

def dn (f : H C c x y) : LaxSliceHom C c (down x) (down y) :=
  ⟨f.mapLeft, castEq (C.str.id1_comp1 x.hom) rfl f.cell⟩

def un (f : LaxSliceHom C c X Y) : H C c (up X) (up Y) :=
  ⟨f.map, PUnit.unit, castEq (C.str.id1_comp1 X.arrow).symm rfl f.cell⟩

theorem du (f : LaxSliceHom C c X Y) : dn (un f) = f := by
  refine homEq (f := dn (un f)) (g := f) rfl ?_
  dsimp only [dn, un]
  exact (castH _ _ _).trans (castH _ _ _)

theorem ud (f : H C c x y) : un (dn f) = f := by
  cases f with
  | mk m r a =>
    change LaxCommaHom.mk m r (castEq (C.str.id1_comp1 x.hom).symm rfl
      (castEq (C.str.id1_comp1 x.hom) rfl a)) = _
    exact congrArg (fun t => LaxCommaHom.mk m r t)
      (eq_of_heq ((castH _ _ _).trans (castH _ _ _)))

theorem source {A B : C.Obj} {i j k l : C.Hom A B} (p : i = j)
    (b : C.TwoCell k l) (a : C.TwoCell i k) (t : C.TwoCell i l)
    (e : C.str.vcomp b a = t) :
    C.str.vcomp b (castEq p rfl a) = castEq p rfl t := by
  cases p
  exact e

theorem norm {f g : H C c x y} (a : LaxCommaTwoCell _ _ f g) :
    C.str.vcomp (C.str.hcomp (C.str.id2 y.hom) a.twoLeft) f.cell = g.cell :=
  a.coh.trans ((congrArg (C.str.vcomp g.cell) (C.str.hcomp_id2 (C.str.id1 c) x.hom)).trans
    (C.str.vcomp_id2 g.cell))

def dnTwo {f g : H C c x y} (a : LaxCommaTwoCell _ _ f g) :
    LaxSliceTwoCell C c (dn f) (dn g) :=
  ⟨a.twoLeft, source (C.str.id1_comp1 x.hom) _ _ _ (norm a)⟩

def unTwo {f g : LaxSliceHom C c X Y} (a : LaxSliceTwoCell C c f g) :
    LaxCommaTwoCell _ _ (un f) (un g) :=
  ⟨a.two, PUnit.unit, by
    exact (source (C.str.id1_comp1 X.arrow).symm _ _ _ a.coh).trans
      ((C.str.vcomp_id2 (un g).cell).symm.trans
        (congrArg (C.str.vcomp (un g).cell) (C.str.hcomp_id2 (C.str.id1 c) X.arrow).symm))⟩

theorem commaEq {f g : H C c x y} {a b : LaxCommaTwoCell _ _ f g}
    (p : a.twoLeft = b.twoLeft) : a = b := by
  cases a
  cases b
  cases p
  rfl

theorem coCast {f g h k : H C c x y} (p : f = h) (q : g = k)
    (a : LaxCommaTwoCell _ _ f g) : HEq (castEq p q a).twoLeft a.twoLeft := by
  cases p
  cases q
  rfl

def comma (C : Strict2Cat.{u}) (c : C.Obj) :
    Strict2CatStruct (O C c) (H C c)
      (LaxCommaTwoCell (id2Functor C) (const2Functor unit2Cat C c)) where
  id1 x := un ((slice C c).id1 (down x))
  comp1 g f := un ((slice C c).comp1 (dn g) (dn f))
  id1_comp1 f := by
    erw [du, (slice C c).id1_comp1]
    exact ud f
  comp1_id1 f := by
    erw [du, (slice C c).comp1_id1]
    exact ud f
  comp1_assoc h g f := by
    erw [du, du, (slice C c).comp1_assoc]
  id2 f := ⟨C.str.id2 f.mapLeft, PUnit.unit, by
    exact (congrArg (fun t => C.str.vcomp t f.cell)
      (C.str.hcomp_id2 _ _)).trans ((C.str.id2_vcomp f.cell).trans
        ((C.str.vcomp_id2 f.cell).symm.trans
          (congrArg (C.str.vcomp f.cell) (C.str.hcomp_id2 _ _).symm)))⟩
  vcomp {x y f g h} b a := ⟨C.str.vcomp b.twoLeft a.twoLeft, PUnit.unit, by
    have e := C.str.interchange (C.str.id2 y.hom) (C.str.id2 y.hom) b.twoLeft a.twoLeft
    exact (congrArg (fun t => C.str.vcomp t f.cell)
      ((congrArg (fun t => C.str.hcomp t (C.str.vcomp b.twoLeft a.twoLeft))
        (C.str.id2_vcomp _).symm).trans e)).trans
      ((C.str.vcomp_assoc _ _ _).trans ((congrArg (C.str.vcomp _) (norm a)).trans
        ((norm b).trans ((C.str.vcomp_id2 h.cell).symm.trans
          (congrArg (C.str.vcomp h.cell) (C.str.hcomp_id2 _ _).symm)))))⟩
  hcomp b a := unTwo ((slice C c).hcomp (dnTwo b) (dnTwo a))
  id2_vcomp a := commaEq (C.str.id2_vcomp a.twoLeft)
  vcomp_id2 a := commaEq (C.str.vcomp_id2 a.twoLeft)
  vcomp_assoc d b a := commaEq (C.str.vcomp_assoc d.twoLeft b.twoLeft a.twoLeft)
  hcomp_id2 g f := commaEq (C.str.hcomp_id2 g.mapLeft f.mapLeft)
  interchange d b a t := commaEq (C.str.interchange d.twoLeft b.twoLeft a.twoLeft t.twoLeft)
  hcomp_id1_left a := commaEq (eq_of_heq ((coCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_left a.twoLeft)))))
  hcomp_id1_right a := commaEq (eq_of_heq ((coCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_id1_right a.twoLeft)))))
  hcomp_assoc d b a := commaEq (eq_of_heq ((coCast _ _ _).trans
    ((castH _ _ _).symm.trans (heq_of_eq (C.str.hcomp_assoc d.twoLeft b.twoLeft a.twoLeft)))))

abbrev K (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Cat :=
  ⟨_, _, _, comma C c⟩

def forward (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Functor (S C c) (K C c) where
  mapObj := up
  mapHom := un
  map_id1 _ := rfl
  map_comp1 g f := by
    change un ((slice C c).comp1 g f) =
      un ((slice C c).comp1 (dn (un g)) (dn (un f)))
    erw [du, du]
    rfl
  mapTwo := unTwo
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := commaEq (eq_of_heq (coCast _ _ _))

def backward (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Functor (K C c) (S C c) where
  mapObj := down
  mapHom := dn
  map_id1 x := du ((slice C c).id1 (down x))
  map_comp1 g f := du ((slice C c).comp1 (dn g) (dn f))
  mapTwo := dnTwo
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := twoEq (eq_of_heq (slCast _ _ _))

theorem funEq {A B : Strict2Cat.{u}} {F G : Strict2Functor A B}
    (p : F.mapObj = G.mapObj)
    (q : ∀ {x y} (f : A.Hom x y), HEq (F.mapHom f) (G.mapHom f))
    (r : ∀ {x y} {f g : A.Hom x y} (a : A.TwoCell f g), HEq (F.mapTwo a) (G.mapTwo a)) :
    F = G := by
  cases F with
  | mk o m i j t =>
    cases G with
    | mk o' m' i' j' t' =>
      dsimp only at p q r
      cases p
      have e : @m = @m' := by
        funext x y f
        exact eq_of_heq (q f)
      cases e
      have d : @t = @t' := by
        funext x y f g a
        exact eq_of_heq (r a)
      cases d
      rfl

theorem slHEq {f g h k : LaxSliceHom C c X Y} (p : f = h) (q : g = k)
    (a : LaxSliceTwoCell C c f g) (b : LaxSliceTwoCell C c h k)
    (e : HEq a.two b.two) : HEq a b := by
  cases p
  cases q
  exact heq_of_eq (twoEq (eq_of_heq e))

theorem coHEq {f g h k : H C c x y} (p : f = h) (q : g = k)
    (a : LaxCommaTwoCell _ _ f g) (b : LaxCommaTwoCell _ _ h k)
    (e : HEq a.twoLeft b.twoLeft) : HEq a b := by
  cases p
  cases q
  exact heq_of_eq (commaEq (eq_of_heq e))

def iso (C : Strict2Cat.{u}) (c : C.Obj) : Strict2Iso (S C c) (K C c) where
  toFun := forward C c
  invFun := backward C c
  left_inv := funEq rfl (fun f => heq_of_eq (du f))
    (fun {_ _ f g} a => slHEq (du f) (du g) (dnTwo (unTwo a)) a HEq.rfl)
  right_inv := funEq rfl (fun f => heq_of_eq (ud f))
    (fun {_ _ f g} a => coHEq (ud f) (ud g) (unTwo (dnTwo a)) a HEq.rfl)

end SliceProof

open SliceProof

theorem OMA.solution : type_of% @OMA.S_mo_68728.main := by
  constructor
  · intro C c
    refine ⟨slice C c, rfl, ?_, ?_, ?_, ?_, ⟨comma C c, ⟨iso C c⟩⟩, ?_, ?_⟩
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intro T
      exact ⟨extract, liftCone, fun _ => rfl, fun _ => rfl⟩
    · intro h
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x y f g a
        exact discreteEq h (h.1 a.two)
      · intro x y f g a b
        exact twoEq (h.2 a.two b.two)
      · intro x y
        exact ⟨strictify h, relax, fun _ => discreteEq h rfl, fun _ => rfl, fun _ => rfl⟩
  · let x : LaxSliceObj exampleCat () := ⟨(), some false⟩
    let y : LaxSliceObj exampleCat () := ⟨(), some true⟩
    refine ⟨exampleCat, (), x, y, ⟨⟨none, ⟨Or.inr ⟨rfl, rfl⟩⟩⟩⟩, ?_, ?_,
      ⟨⟨none, ⟨Or.inr ⟨rfl, rfl⟩⟩⟩⟩, ?_⟩
    · intro f
      have e : some true = some false := f.comm
      cases e
    · intro f
      have e : rel (some true) (some false) := f.cell.down
      rcases e with h | ⟨h, _⟩ <;> cases h
    · intro f
      have e : rel (some true) (some false) := f.cell.down
      rcases e with h | ⟨h, _⟩ <;> cases h
