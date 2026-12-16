import OMAStatements.S_mo_506096

open OMA.S_mo_506096

namespace EndProof

lemma square {D : SmallCat} {X Y P : D.Obj} (p : X = P) (q : Y = P)
    (a : D.Hom X Y) (f : D.Hom X X) (g : D.Hom Y Y)
    (h : D.comp a f = D.comp g a) :
    D.comp (castHom p q a) (castHom p p f) =
      D.comp (castHom q q g) (castHom p q a) := by
  cases p
  cases q
  exact h

def loopCat : PointedCat where
  cat := {
    Obj := Unit
    Hom := fun _ _ => Bool
    id := fun _ => true
    comp := fun g f => g && f
    id_comp := fun f => by cases f <;> rfl
    comp_id := fun f => by cases f <;> rfl
    comp_assoc := fun h g f => Bool.and_assoc h g f }
  pt := ()

def keep : PointedFunctor loopCat loopCat :=
  ⟨⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩

def erase : PointedFunctor loopCat loopCat :=
  ⟨⟨id, fun _ => true, fun _ => rfl, fun _ _ => rfl⟩, rfl⟩

def Arrow (x y : Bool) := PLift (x = true → y = true)

lemma thin {x y : Bool} (a b : Arrow x y) : a = b := by
  cases a
  cases b
  rfl

def reflA (x : Bool) : Arrow x x := ⟨id⟩

def chain {x y z : Bool} (g : Arrow y z) (f : Arrow x y) : Arrow x z :=
  ⟨fun h => g.down (f.down h)⟩

def meet {x y z w : Bool} (a : Arrow x y) (b : Arrow z w) :
    Arrow (x && z) (y && w) :=
  ⟨fun h => Bool.and_eq_true_iff.mpr
    ⟨a.down (Bool.and_eq_true_iff.mp h).1, b.down (Bool.and_eq_true_iff.mp h).2⟩⟩

def orderCat : SmallCat where
  Obj := Bool
  Hom := Arrow
  id := reflA
  comp := chain
  id_comp := fun _ => thin _ _
  comp_id := fun _ => thin _ _
  comp_assoc := fun _ _ _ => thin _ _

def mon : StrictMonCat where
  cat := orderCat
  unit := true
  tensor := Bool.and
  tensorHom := meet
  tensorHom_id := fun _ _ => thin _ _
  tensorHom_comp := fun _ _ _ _ => thin _ _
  tensor_unit_left := fun x => by cases x <;> rfl
  tensor_unit_right := fun x => by cases x <;> rfl
  tensor_assoc := Bool.and_assoc

def same : CatFunctor orderCat orderCat :=
  ⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

def fixed (x : Bool) : CatFunctor orderCat orderCat :=
  ⟨fun _ => x, fun _ => reflA x, fun _ => rfl, fun _ _ => thin _ _⟩

def up : NatTrans same (fixed true) :=
  ⟨fun _ => ⟨fun _ => rfl⟩, fun _ => thin _ _⟩

def adjId : Adjunction same same :=
  ⟨reflA, fun _ => thin _ _, reflA, fun _ => thin _ _,
    fun _ => thin _ _, fun _ => thin _ _⟩

def adjConst : Adjunction (fixed false) (fixed true) :=
  ⟨up.app, fun _ => thin _ _, fun _ => ⟨fun h => by cases h⟩,
    fun _ => thin _ _, fun _ => thin _ _, fun _ => thin _ _⟩

def two : PointedTwoCat where
  twoCat := {
    Obj := Unit
    Hom1 := fun _ _ => Bool
    Hom2 := Arrow
    id1 := fun _ => true
    comp1 := fun g f => g && f
    id1_comp1 := fun f => by cases f <;> rfl
    comp1_id1 := fun f => by cases f <;> rfl
    comp1_assoc := fun h g f => Bool.and_assoc h g f
    id2 := reflA
    vcomp2 := chain
    id2_vcomp2 := fun _ => thin _ _
    vcomp2_id2 := fun _ => thin _ _
    vcomp2_assoc := fun _ _ _ => thin _ _
    hcomp2 := fun g f => meet g f
    hcomp2_id2 := fun _ _ => thin _ _
    interchange := fun _ _ _ _ => thin _ _
    hcomp2_id1_left := fun _ => thin _ _
    hcomp2_id1_right := fun _ => thin _ _ }
  pt := ()

def topTwo : PointedTwoFunctor two two :=
  ⟨id, fun _ => true, fun _ => reflA true, fun _ => rfl, fun _ _ => rfl,
    fun _ => thin _ _, fun _ _ => thin _ _, rfl⟩

def sameTwo : PointedTwoFunctor two two :=
  ⟨id, fun f => f, fun a => a, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl, rfl⟩

def zeroTwo : StrictTwoNatTrans topTwo sameTwo where
  comp1 := fun _ => false
  nat1 := fun f => by cases f <;> rfl
  nat2 := fun _ => thin _ _

lemma transport {A : Type} {T : A → A → Type} {x y u v : A}
    (p : x = u) (q : y = v) (a : T x y) (b : T u v)
    (h : q ▸ (p ▸ a : T u y) = b) : HEq a b := by
  cases p
  cases q
  exact heq_of_eq h

lemma onObjects {D : StrictTwoCat} {X Y P : D.Obj} (p : X = P) (q : Y = P)
    (a : D.Hom1 X Y) (ha : castHom1 p q a = D.id1 P)
    (f : D.Hom1 X X) (g : D.Hom1 Y Y) (h : D.comp1 a f = D.comp1 g a) :
    castHom1 p p f = castHom1 q q g := by
  cases p
  cases q
  change a = D.id1 X at ha
  rw [ha, D.id1_comp1, D.comp1_id1] at h
  exact h

lemma onCells {D : StrictTwoCat} {X Y P : D.Obj} (p : X = P) (q : Y = P)
    (a : D.Hom1 X Y) (ha : castHom1 p q a = D.id1 P)
    {f g : D.Hom1 X X} {u v : D.Hom1 Y Y} (s : D.Hom2 f g) (t : D.Hom2 u v)
    (h : HEq (D.hcomp2 (D.id2 a) s) (D.hcomp2 t (D.id2 a))) :
    HEq (castEndHom2 p s) (castEndHom2 q t) := by
  cases p
  cases q
  change a = D.id1 X at ha
  subst a
  exact HEq.trans (transport (T := @D.Hom2 X X) (D.id1_comp1 f) (D.id1_comp1 g)
    _ s (D.hcomp2_id1_left s)).symm (h.trans
      (transport (T := @D.Hom2 X X) (D.comp1_id1 u) (D.comp1_id1 v)
        _ t (D.hcomp2_id1_right t)))

lemma naturalId {D : SmallCat} {x y u v : D.Obj} (p : x = u) (q : y = v)
    (s : D.Hom x y) (t : D.Hom u v) (h : HEq s t) :
    D.comp (castHom rfl q (D.id y)) s = D.comp t (castHom rfl p (D.id x)) := by
  cases p
  cases q
  change D.comp (D.id y) s = D.comp t (D.id x)
  rw [D.id_comp, D.comp_id]
  exact eq_of_heq h

lemma induced {B E : PointedTwoCat} (F G : PointedTwoFunctor B E)
    (α : StrictTwoNatTrans F G)
    (ha : castHom1 F.map_pt G.map_pt (α.comp1 B.pt) = E.twoCat.id1 E.pt) :
    Nonempty (NatTrans (endFunctor F) (endFunctor G)) := by
  have p : ∀ f, (endFunctor F).obj f = (endFunctor G).obj f :=
    fun f => onObjects F.map_pt G.map_pt _ ha _ _ (α.nat1 f)
  refine ⟨⟨fun f => castHom rfl (p f) ((endCat E).id _), ?_⟩⟩
  intro f g θ
  apply naturalId (D := endCat E) (p f) (p g)
  apply onCells F.map_pt G.map_pt _ ha (F.map2 θ) (G.map2 θ)
  exact transport (T := @E.twoCat.Hom2 (F.obj B.pt) (G.obj B.pt))
    (α.nat1 f) (α.nat1 g) _ _ (α.nat2 θ)

lemma transEq {C D : SmallCat} {F G : CatFunctor C D} {a b : NatTrans F G}
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

lemma counitMate {C D : SmallCat} {F G : CatFunctor C D} {R S : CatFunctor D C}
    (A : Adjunction F R) (B : Adjunction G S) (α : NatTrans F G) (Y : D.Obj) :
    D.comp (A.counit Y) (F.map ((mate A B α).app Y)) =
      D.comp (B.counit Y) (α.app (S.obj Y)) := by
  dsimp only [mate]
  rw [F.map_comp, ← D.comp_assoc, ← A.counit_nat, D.comp_assoc,
    A.triangle_left, D.comp_id]

lemma composeMate {C D : SmallCat} {F G H : CatFunctor C D} {R S T : CatFunctor D C}
    (A : Adjunction F R) (B : Adjunction G S) (K : Adjunction H T)
    (β : NatTrans G H) (α : NatTrans F G) :
    mate A K (NatTrans.vcomp β α) =
      NatTrans.vcomp (mate A B α) (mate B K β) := by
  apply transEq
  intro Y
  let m := (mate B K β).app Y
  change C.comp (R.map (D.comp (K.counit Y)
      (D.comp (β.app (T.obj Y)) (α.app (T.obj Y))))) (A.unit (T.obj Y)) =
    C.comp (C.comp (R.map (D.comp (B.counit Y) (α.app (S.obj Y))))
      (A.unit (S.obj Y))) m
  rw [C.comp_assoc, A.unit_nat, ← C.comp_assoc, ← R.map_comp,
    D.comp_assoc (B.counit Y), α.natural, ← D.comp_assoc (B.counit Y),
    counitMate B K β Y, D.comp_assoc]

end EndProof

open EndProof

theorem OMA.solution : type_of% @OMA.S_mo_506096.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro C D F G α a b ha hab _
    have conj : ∀ f, endMap G f = D.cat.comp (D.cat.comp a (endMap F f)) b := by
      intro f
      have h := square F.map_pt G.map_pt _ _ _ (α.natural f)
      rw [ha] at h
      unfold endMap
      rw [h, D.cat.comp_assoc, hab, D.cat.comp_id]
    refine ⟨conj, ?_⟩
    intro comm f
    rw [conj f, comm a (endMap F f), D.cat.comp_assoc, hab, D.cat.comp_id]
  · refine ⟨loopCat, loopCat, keep, erase, ⟨fun _ => false, fun _ => rfl⟩,
      fun u v => Bool.and_comm u v, false, ?_⟩
    exact Bool.false_ne_true
  · intro C D F G α f
    have h := square F.map_unit G.map_unit _ _ _ (α.trans.natural f)
    rw [α.unit_coh, D.cat.id_comp, D.cat.comp_id] at h
    exact h
  · let F : StrictMonFunctor mon mon := ⟨same, rfl, fun _ _ => rfl⟩
    let G : StrictMonFunctor mon mon := ⟨fixed true, rfl, fun _ _ => rfl⟩
    refine ⟨mon, mon, F, G, ⟨up, thin _ _⟩, false, ?_⟩
    intro ⟨i, _⟩
    exact Bool.false_ne_true (i.down rfl)
  · intro B E F G α h
    exact induced F G α h
  · refine ⟨two, two, topTwo, sameTwo, zeroTwo, ?_⟩
    intro a
    exact Bool.false_ne_true ((a.app false).down rfl)
  · intro C D F R A
    apply transEq
    intro Y
    dsimp only [mate, NatTrans.id]
    rw [D.comp_id, A.triangle_right]
  · intro C D F G H R S T A B K β α
    exact composeMate A B K β α
  · refine ⟨orderCat, orderCat, fixed false, same, fixed true, same, adjConst, adjId,
      ⟨fun _ => ⟨fun h => by cases h⟩, fun _ => thin _ _⟩, ?_⟩
    intro a
    exact Bool.false_ne_true ((a.app false).down rfl)
