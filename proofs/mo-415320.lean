import OMAStatements.S_mo_415320

open OMA.S_mo_415320
namespace Lifts
variable {S E : Cat}

lemma back {a b c d : S.Obj} (h : a = b) (i : c = d)
    (u : S.Hom a c) (v : S.Hom b d) :
    OverEq h i u v ↔ u = (h.symm ▸ (i.symm ▸ v : S.Hom b c) : S.Hom a c) := by
  cases h
  cases i
  rfl

lemma joinOver {a b c d e f : S.Obj} {h : a = b} {i : c = d} {j : e = f}
    {u : S.Hom a c} {v : S.Hom b d} {w : S.Hom c e} {t : S.Hom d f}
    (hw : OverEq i j w t) (hu : OverEq h i u v) :
    OverEq h j (S.comp w u) (S.comp t v) := by
  cases h
  cases i
  cases j
  exact congrArg₂ (fun g f => S.comp g f) (show w = t from hw) (show u = v from hu)

variable {p : Fun E S} {a b c : S.Obj} {x : FiberObj p a} {y : FiberObj p b}
  {z : FiberObj p c} {f : S.Hom a b} {g : S.Hom b c}

lemma chain {u : E.Hom x.ob y.ob} {v : E.Hom y.ob z.ob}
    (hv : OverEq y.over z.over (p.map v) g) (hu : OverEq x.over y.over (p.map u) f)
    {t : S.Hom a c} (h : S.comp g f = t) :
    OverEq x.over z.over (p.map (E.comp v u)) t := by
  erw [p.map_comp, ← h]
  exact joinOver hv hu

lemma extF {w : FiberObj p a} {u v : FiberHom p x w} (h : u.mor = v.mor) : u = v := by
  cases u
  cases v
  congr

def pull {v : E.Hom y.ob z.ob} (D : CartesianData p v)
    (hv : OverEq y.over z.over (p.map v) g) (u : E.Hom x.ob z.ob)
    {t : S.Hom a c} (hu : OverEq x.over z.over (p.map u) t)
    (f : S.Hom a b) (h : S.comp g f = t) :
    {w : E.Hom x.ob y.ob // E.comp v w = u ∧ OverEq x.over y.over (p.map w) f} := by
  let r : S.Hom (p.obj x.ob) (p.obj y.ob) :=
    x.over.symm ▸ (y.over.symm ▸ f : S.Hom a (p.obj y.ob))
  have hr : OverEq x.over y.over r f := by
    exact (back _ _ _ _).mpr (by rfl)
  have he := joinOver hv hr
  erw [h, back] at he
  erw [back] at hu
  let e := he.trans hu.symm
  exact ⟨D.factor u r e, D.factor_comp u r e, by erw [D.factor_over]; exact hr⟩

def push {v : E.Hom x.ob y.ob} (D : CocartesianData p v)
    (hv : OverEq x.over y.over (p.map v) f) (u : E.Hom x.ob z.ob)
    {t : S.Hom a c} (hu : OverEq x.over z.over (p.map u) t)
    (g : S.Hom b c) (h : S.comp g f = t) :
    {w : E.Hom y.ob z.ob // E.comp w v = u ∧ OverEq y.over z.over (p.map w) g} := by
  let r : S.Hom (p.obj y.ob) (p.obj z.ob) :=
    y.over.symm ▸ (z.over.symm ▸ g : S.Hom b (p.obj z.ob))
  have hr : OverEq y.over z.over r g := by
    exact (back _ _ _ _).mpr (by rfl)
  have he := joinOver hr hv
  erw [h, back] at he
  erw [back] at hu
  let e := he.trans hu.symm
  exact ⟨D.factor u r e, D.factor_comp u r e, by erw [D.factor_over]; exact hr⟩

lemma cancelC {v : E.Hom y.ob z.ob} (D : CartesianData p v)
    {u w : E.Hom x.ob y.ob} (hu : OverEq x.over y.over (p.map u) f)
    (hw : OverEq x.over y.over (p.map w) f) (h : E.comp v u = E.comp v w) : u = w := by
  erw [back] at hu hw
  exact D.factor_uniq _ _ _ _ h hu rfl hw

lemma cancelK {v : E.Hom x.ob y.ob} (D : CocartesianData p v)
    {u w : E.Hom y.ob z.ob} (hu : OverEq y.over z.over (p.map u) g)
    (hw : OverEq y.over z.over (p.map w) g) (h : E.comp u v = E.comp w v) : u = w := by
  erw [back] at hu hw
  exact D.factor_uniq _ _ _ _ h hu rfl hw

variable (P : BicartFib S) (f : S.Hom a b)
def up {x : FiberObj P.proj a} {y : FiberObj P.proj b}
    (u : P.total.Hom x.ob y.ob) (h : OverEq x.over y.over (P.proj.map u) f) :
    {w : FiberHom P.proj (P.pfObj f x) y // P.total.comp w.mor (P.pfMor f x) = u} :=
  let r := push (P.pfCocart f x) (P.pfOver f x) u h _ (S.id_comp f)
  ⟨⟨r.val, r.property.2⟩, r.property.1⟩

def dn {x : FiberObj P.proj a} {y : FiberObj P.proj b}
    (u : P.total.Hom x.ob y.ob) (h : OverEq x.over y.over (P.proj.map u) f) :
    {w : FiberHom P.proj x (P.pbObj f y) // P.total.comp (P.pbMor f y) w.mor = u} :=
  let r := pull (P.pbCart f y) (P.pbOver f y) u h _ (S.comp_id f)
  ⟨⟨r.val, r.property.2⟩, r.property.1⟩

def leftMap {x y : FiberObj P.proj a} (u : FiberHom P.proj x y) :=
  up P f _ (chain (P.pfOver f y) u.over (S.comp_id f))

def rightMap {x y : FiberObj P.proj b} (u : FiberHom P.proj x y) :=
  dn P f _ (chain u.over (P.pbOver f x) (S.id_comp f))

lemma eqK {x : FiberObj P.proj a} {y : FiberObj P.proj b}
    {u v : FiberHom P.proj (P.pfObj f x) y}
    (h : P.total.comp u.mor (P.pfMor f x) = P.total.comp v.mor (P.pfMor f x)) : u = v :=
  extF (cancelK (P.pfCocart f x) u.over v.over h)

lemma eqC {x : FiberObj P.proj a} {y : FiberObj P.proj b}
    {u v : FiberHom P.proj x (P.pbObj f y)}
    (h : P.total.comp (P.pbMor f y) u.mor = P.total.comp (P.pbMor f y) v.mor) : u = v :=
  extF (cancelC (P.pbCart f y) u.over v.over h)

def left : Fun (fiberCat P.proj a) (fiberCat P.proj b) where
  obj := P.pfObj f
  map u := (leftMap P f u).val
  map_id x := by
    apply eqK P f
    erw [(leftMap P f _).property]
    dsimp only [fiberCat]
    erw [P.total.comp_id, P.total.id_comp]
  map_comp g u := by
    apply eqK P f
    erw [(leftMap P f _).property]
    dsimp only [fiberCat]
    erw [P.total.comp_assoc, (leftMap P f u).property, ← P.total.comp_assoc (leftMap P f g).val.mor,
      (leftMap P f g).property, P.total.comp_assoc]

def right : Fun (fiberCat P.proj b) (fiberCat P.proj a) where
  obj := P.pbObj f
  map u := (rightMap P f u).val
  map_id x := by
    apply eqC P f
    erw [(rightMap P f _).property]
    dsimp only [fiberCat]
    erw [P.total.comp_id, P.total.id_comp]
  map_comp g u := by
    apply eqC P f
    erw [(rightMap P f _).property]
    dsimp only [fiberCat]
    erw [← P.total.comp_assoc, (rightMap P f g).property, P.total.comp_assoc _ _ (rightMap P f u).val.mor,
      (rightMap P f u).property, P.total.comp_assoc]

def adj : Adjunction (left P f) (right P f) where
  unit := {
    app := fun x => (dn P f _ (P.pfOver f x)).val
    naturality := by
      intro x y u
      apply eqC P f
      dsimp only [Fun.comp, Fun.id, left, right, fiberCat]
      erw [← P.total.comp_assoc, (rightMap P f _).property, P.total.comp_assoc,
        (dn P f _ (P.pfOver f x)).property, (leftMap P f u).property,
        ← P.total.comp_assoc, (dn P f _ (P.pfOver f y)).property] }
  counit := {
    app := fun y => (up P f _ (P.pbOver f y)).val
    naturality := by
      intro x y u
      apply eqK P f
      dsimp only [Fun.comp, Fun.id, left, right, fiberCat]
      erw [P.total.comp_assoc, (up P f _ (P.pbOver f x)).property,
        P.total.comp_assoc, (leftMap P f _).property, ← P.total.comp_assoc,
        (up P f _ (P.pbOver f y)).property, (rightMap P f u).property] }
  left_triangle x := by
    apply eqK P f
    dsimp only [Fun.id, Fun.comp, left, right, fiberCat]
    erw [P.total.comp_assoc, (leftMap P f _).property, ← P.total.comp_assoc,
      (up P f _ (P.pbOver f _)).property, (dn P f _ (P.pfOver f x)).property,
      P.total.id_comp]
  right_triangle y := by
    apply eqC P f
    dsimp only [Fun.id, Fun.comp, left, right, fiberCat]
    erw [← P.total.comp_assoc, (rightMap P f _).property, P.total.comp_assoc,
      (dn P f _ (P.pfOver f _)).property, (up P f _ (P.pbOver f y)).property,
      P.total.comp_id]

variable {P} {s : S.Obj} {X Y Z W : FiberObj P.proj s} {A B C : SliceObj S s}

structure Pair (P : BicartFib S) {s : S.Obj} (X : FiberObj P.proj s)
    (A : SliceObj S s) (Y : FiberObj P.proj s) where
  mid : FiberObj P.proj A.dom
  l : P.total.Hom mid.ob X.ob
  r : P.total.Hom mid.ob Y.ob
  lo : OverEq mid.over X.over (P.proj.map l) A.hom
  ro : OverEq mid.over Y.over (P.proj.map r) A.hom
  lc : CartesianData P.proj l
  rc : CocartesianData P.proj r

section
variable (D : Pair P X A Y) (F : Pair P X B Z) (G : Pair P X C W)

def step (h : SliceHom A B) :=
  pull F.lc F.lo D.l D.lo h.mor h.comm

def move (h : SliceHom A B) :=
  push D.rc D.ro _ (chain F.ro (step D F h).property.2 h.comm) _ (S.id_comp A.hom)

def arrow (h : SliceHom A B) : FiberHom P.proj Y Z :=
  ⟨(move D F h).val, (move D F h).property.2⟩

def Square (h : SliceHom A B) (v : FiberHom P.proj Y Z) : Prop :=
  ∃ u : P.total.Hom D.mid.ob F.mid.ob, P.total.comp F.l u = D.l ∧
    OverEq D.mid.over F.mid.over (P.proj.map u) h.mor ∧
    P.total.comp v.mor D.r = P.total.comp F.r u

lemma sq (h : SliceHom A B) : Square D F h (arrow D F h) :=
  ⟨_, (step D F h).property.1, (step D F h).property.2, (move D F h).property.1⟩

lemma uniq {h : SliceHom A B} {u v : FiberHom P.proj Y Z}
    (hu : Square D F h u) (hv : Square D F h v) : u = v := by
  obtain ⟨i, hi, oi, ei⟩ := hu
  obtain ⟨j, hj, oj, ej⟩ := hv
  have e := cancelC F.lc oi oj (hi.trans hj.symm)
  exact extF (cancelK D.rc u.over v.over (by rw [ei, ej, e]))

lemma combine {h : SliceHom A B} {i : SliceHom B C} {j : SliceHom A C}
    {u : FiberHom P.proj Y Z} {v : FiberHom P.proj Z W}
    (hv : Square F G i v) (hu : Square D F h u) (e : S.comp i.mor h.mor = j.mor) :
    Square D G j ((fiberCat P.proj s).comp v u) := by
  obtain ⟨m, hm, om, em⟩ := hu
  obtain ⟨n, hn, on', en⟩ := hv
  refine ⟨_, ?_, chain on' om e, ?_⟩
  · rw [← P.total.comp_assoc, hn, hm]
  · dsimp only [fiberCat]
    rw [P.total.comp_assoc, em, ← P.total.comp_assoc, en, P.total.comp_assoc]

lemma reflSq : Square D D ((sliceCat S s).id A) ((fiberCat P.proj s).id Y) :=
  ⟨_, P.total.comp_id _, ((fiberCat P.proj A.dom).id D.mid).over,
    (P.total.id_comp _).trans (P.total.comp_id _).symm⟩

def standard (X : FiberObj P.proj s) (A : SliceObj S s) :
    Pair P X A (P.pfObj A.hom (P.pbObj A.hom X)) :=
  ⟨_, _, _, P.pbOver _ _, P.pfOver _ _, P.pbCart _ _, P.pfCocart _ _⟩

def coun (P : BicartFib S) (X : FiberObj P.proj s) :
    Fun (sliceCat S s) (fiberCat P.proj s) where
  obj A := P.pfObj A.hom (P.pbObj A.hom X)
  map {A B} h := arrow (standard X A) (standard X B) h
  map_id _ := uniq _ _ (sq _ _ _) (reflSq _)
  map_comp g h := uniq _ _ (sq _ _ _) (combine _ _ _ (sq _ _ g) (sq _ _ h) rfl)

lemma compat {h : SliceHom A B} {u : FiberHom P.proj Y Z}
    (hu : Square D F h u) {v : FiberHom P.proj Y X} {w : FiberHom P.proj Z X}
    (hv : P.total.comp v.mor D.r = D.l) (hw : P.total.comp w.mor F.r = F.l) :
    (fiberCat P.proj s).comp w u = v := by
  obtain ⟨m, hm, _, em⟩ := hu
  apply extF
  apply cancelK D.rc (FiberHom.over _) v.over
  dsimp only [fiberCat]
  rw [P.total.comp_assoc, em, ← P.total.comp_assoc, hw, hm, hv]

def eps (P : BicartFib S) (X : FiberObj P.proj s) :
    NatTrans (coun P X) (Fun.const (sliceCat S s) (fiberCat P.proj s) X) where
  app A := (up P A.hom _ (P.pbOver A.hom X)).val
  naturality {A B} h := by
    refine ((fiberCat P.proj s).id_comp _).trans (Eq.symm ?_)
    exact compat _ _ (sq (standard X A) (standard X B) h)
      (up P A.hom _ (P.pbOver A.hom X)).property (up P B.hom _ (P.pbOver B.hom X)).property

lemma good (P : BicartFib S) (X : FiberObj P.proj s) :
    IsCounitFunctor P s X (coun P X) (eps P X) := by
  refine ⟨fun _ => rfl, fun A => (up P A.hom _ (P.pbOver A.hom X)).property, ?_⟩
  intro A B h u hu ou
  have t := (step (standard X A) (standard X B) h).property
  have e := cancelC (P.pbCart B.hom X) t.2 ou (t.1.trans hu.symm)
  exact (move (standard X A) (standard X B) h).property.1.trans
    (congrArg (fun m => P.total.comp (P.pfMor B.hom (P.pbObj B.hom X)) m) e)

end
variable {U V : Fun (sliceCat S s) (fiberCat P.proj s)}
  {eU : NatTrans U (Fun.const (sliceCat S s) (fiberCat P.proj s) X)}
  {eV : NatTrans V (Fun.const (sliceCat S s) (fiberCat P.proj s) X)}

structure System (e : NatTrans U (Fun.const (sliceCat S s) (fiberCat P.proj s) X)) where
  d : ∀ A : SliceObj S s, Pair P X A (U.obj A)
  ep : ∀ A, P.total.comp (e.app A).mor (d A).r = (d A).l
  sqr : ∀ {A B : SliceObj S s} (h : SliceHom A B), Square (d A) (d B) h (U.map h)

def shift (X : FiberObj P.proj s) (A : SliceObj S s)
    (h : Y = P.pfObj A.hom (P.pbObj A.hom X)) : Pair P X A Y where
  mid := P.pbObj A.hom X
  l := P.pbMor A.hom X
  r := Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj A.hom X).ob w.ob)
    (P.pfMor A.hom (P.pbObj A.hom X)) h.symm
  lo := P.pbOver _ _
  ro := by subst Y; exact P.pfOver _ _
  lc := P.pbCart _ _
  rc := by subst Y; exact P.pfCocart _ _

noncomputable def pack (h : IsCounitFunctor P s X U eU) : System (P := P) eU := by
  let d := fun A => shift X A (h.choose A)
  refine ⟨d, h.choose_spec.1, ?_⟩
  intro A B i
  have t := (step (d A) (d B) i).property
  exact ⟨_, t.1, t.2, h.choose_spec.2 i _ t.1 t.2⟩

variable (M : System (P := P) eU) (N : System (P := P) eV)

include M N in
def comparison : NatTrans U V where
  app A := arrow (M.d A) (N.d A) ((sliceCat S s).id A)
  naturality {A B} h := by
    apply uniq (M.d A) (N.d B) (h := h)
    · exact combine _ _ _ (N.sqr h) (sq _ _ ((sliceCat S s).id A)) (S.comp_id _)
    · exact combine _ _ _ (sq _ _ ((sliceCat S s).id B)) (M.sqr h) (S.id_comp _)

lemma inverse (A : SliceObj S s) :
    (fiberCat P.proj s).comp ((comparison M N).app A) ((comparison N M).app A) =
      (fiberCat P.proj s).id (V.obj A) :=
  uniq _ _ (combine _ _ _ (sq _ _ ((sliceCat S s).id A))
    (sq _ _ ((sliceCat S s).id A)) (S.id_comp _)) (reflSq (N.d A))

include M N in
def iso : NatIso U V :=
  ⟨comparison M N, comparison N M, inverse M N, inverse N M⟩

lemma respects (A : SliceObj S s) :
    (fiberCat P.proj s).comp (eV.app A) ((iso M N).hom.app A) = eU.app A :=
  compat _ _ (sq (M.d A) (N.d A) ((sliceCat S s).id A)) (M.ep A) (N.ep A)

variable {Q : BicartFib S} (H : BicartMor P Q)
lemma relay {a b c d e f : S.Obj} {h : a = b} {i : c = d} {j : b = e} {k : d = f}
    {u : S.Hom a c} {v : S.Hom b d} {w : S.Hom e f}
    (hu : OverEq h i u v) (hv : OverEq j k v w) :
    OverEq (h.trans j) (i.trans k) u w := by
  cases h
  cases i
  cases j
  cases k
  exact (show u = v from hu).trans hv

lemma mapped {x : FiberObj P.proj a} {y : FiberObj P.proj b}
    {u : P.total.Hom x.ob y.ob} {t : S.Hom a b}
    (hu : OverEq x.over y.over (P.proj.map u) t) :
    OverEq ((fiberFun H a).obj x).over ((fiberFun H b).obj y).over
      (Q.proj.map (H.toFun.map u)) t :=
  relay (H.comm_map u) hu

def imagePair (D : Pair P X A Y) :
    Pair Q ((fiberFun H s).obj X) A ((fiberFun H s).obj Y) :=
  ⟨(fiberFun H A.dom).obj D.mid, _, _, mapped H D.lo, mapped H D.ro,
    H.preserves_cart _ D.lc, H.preserves_cocart _ D.rc⟩

def imageEps (e : NatTrans U (Fun.const (sliceCat S s) (fiberCat P.proj s) X)) :
    NatTrans (Fun.comp (fiberFun H s) U)
      (Fun.const (sliceCat S s) (fiberCat Q.proj s) ((fiberFun H s).obj X)) where
  app A := (fiberFun H s).map (e.app A)
  naturality {A B} i := by
    refine ((fiberCat Q.proj s).id_comp _).trans ?_
    have t := ((fiberCat P.proj s).id_comp (e.app A)).symm.trans (e.naturality i)
    exact (congrArg (fun u => (fiberFun H s).map u) t).trans
      ((fiberFun H s).map_comp _ _)

def imageSys : System (P := Q) (imageEps H eU) where
  d A := imagePair H (M.d A)
  ep A := (H.toFun.map_comp _ _).symm.trans (congrArg (fun u => H.toFun.map u) (M.ep A))
  sqr {A B} i := by
    obtain ⟨u, h, o, e⟩ := M.sqr i
    exact ⟨H.toFun.map u,
      (H.toFun.map_comp _ _).symm.trans (congrArg (fun v => H.toFun.map v) h),
      mapped H o, (H.toFun.map_comp _ _).symm.trans
        ((congrArg (fun v => H.toFun.map v) e).trans (H.toFun.map_comp _ _))⟩

lemma reverseOver {a b : S.Obj} {h : a = s} {i : b = s}
    {u : S.Hom a b} {v : S.Hom b a} (hu : OverEq h i u (S.id s))
    (e : S.comp u v = S.id b) : OverEq i h v (S.id s) := by
  cases h
  cases i
  rw [show u = S.id _ from hu, S.id_comp] at e
  exact e

def rev {x y : FiberObj p s} (u : FiberHom p x y) (v : E.Hom y.ob x.ob)
    (e : E.comp u.mor v = E.id y.ob) : FiberHom p y x :=
  ⟨v, reverseOver u.over (by rw [← p.map_comp, e, p.map_id])⟩

lemma idOver {t : S.Obj} (h : t = s) : OverEq h h (S.id t) (S.id s) := by
  cases h
  rfl

variable (T : BicartEquiv P Q) (s : S.Obj)

def equivalence : CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s) where
  toFun := fiberFun T.toMor s
  invFun := fiberFun T.invMor s
  unitIso := {
    hom := {
      app := fun x => ⟨_, relay (T.unit_over x.ob) (idOver x.over)⟩
      naturality := fun u => extF (T.unitIso.hom.naturality u.mor) }
    inv := {
      app := fun x => rev ⟨_, relay (T.unit_over x.ob) (idOver x.over)⟩
        (T.unitIso.inv.app x.ob) (T.unitIso.hom_inv x.ob)
      naturality := fun u => extF (T.unitIso.inv.naturality u.mor) }
    hom_inv := fun x => extF (T.unitIso.hom_inv x.ob)
    inv_hom := fun x => extF (T.unitIso.inv_hom x.ob) }
  counitIso := {
    hom := {
      app := fun x => ⟨_, relay (T.counit_over x.ob) (idOver x.over)⟩
      naturality := fun u => extF (T.counitIso.hom.naturality u.mor) }
    inv := {
      app := fun x => rev ⟨_, relay (T.counit_over x.ob) (idOver x.over)⟩
        (T.counitIso.inv.app x.ob) (T.counitIso.hom_inv x.ob)
      naturality := fun u => extF (T.counitIso.inv.naturality u.mor) }
    hom_inv := fun x => extF (T.counitIso.hom_inv x.ob)
    inv_hom := fun x => extF (T.counitIso.inv_hom x.ob) }

lemma shiftMap {X Y : FiberObj P.proj s} (A : SliceObj S s)
    (h : Y = P.pfObj A.hom (P.pbObj A.hom X)) :
    H.toFun.map (shift X A h).r =
      Eq.ndrec (motive := fun w =>
        Q.total.Hom (H.toFun.obj (P.pbObj A.hom X).ob) ((fiberFun H s).obj w).ob)
        (H.toFun.map (P.pfMor A.hom (P.pbObj A.hom X))) h.symm := by
  subst Y
  rfl

end Lifts
open Lifts

theorem OMA.solution : type_of% @OMA.S_mo_415320.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S P a b f
    exact ⟨left P f, right P f, fun _ => rfl, fun _ => rfl, ⟨adj P f⟩⟩
  · intro S P s X
    refine ⟨⟨coun P X, eps P X, good P X⟩, ?_⟩
    intro U e V d h k
    exact ⟨iso (pack h) (pack k), respects (pack h) (pack k)⟩
  · intro S P Q T s X U e V d h k
    let M := imageSys (pack h) T.toMor
    let N := pack k
    refine ⟨⟨equivalence T s, rfl⟩, iso M N, respects M N, ?_⟩
    intro Ψ hΨ A
    let i := (sliceCat S s).id A
    have t := (step (M.d A) (N.d A) i).property
    apply uniq (M.d A) (N.d A) (h := i) _ (sq _ _ i)
    refine ⟨_, t.1, t.2, ?_⟩
    have w := hΨ A (h.choose A) (k.choose A) _ t.1 t.2
    erw [← shiftMap T.toMor s A (h.choose A)] at w
    exact w
