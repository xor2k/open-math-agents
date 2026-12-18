import OMAStatements.S_mo_132710
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_132710

namespace DeRham

variable {A B C D : AbGrp}

local instance group (G : AbGrp) : AddCommGroup G.Carrier :=
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add G.add_left_neg with
    add_comm := G.add_comm }

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  exact add_left_cancel ((add_zero (f.toFun A.zero)).trans h) |>.symm

lemma mn (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  symm
  apply neg_eq_of_add_eq_zero_left
  change B.add _ _ = B.zero
  rw [← f.map_add, A.add_left_neg, mz]

lemma ms (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub A x y) = abSub B (f.toFun x) (f.toFun y) := by
  rw [abSub, f.map_add, mn]; rfl

lemma sz (x : A.Carrier) : abSub A x A.zero = x := sub_zero x
lemma se (x y : A.Carrier) : abSub A x y = A.zero ↔ x = y := sub_eq_zero
lemma nn (x : A.Carrier) : A.neg (A.neg x) = x := neg_neg x
lemma az (x : A.Carrier) : A.add x A.zero = x := add_zero x

lemma inj (f : AbHom A B) (h : ∀ x, f.toFun x = B.zero → x = A.zero) : IsInj f := by
  intro x y e
  apply (se x y).mp
  apply h
  rw [ms, e, (se _ _).mpr rfl]

def comp (g : AbHom B C) (f : AbHom A B) : AbHom A C :=
  ⟨fun x => g.toFun (f.toFun x), fun x y => by rw [f.map_add, g.map_add]⟩

lemma inverse (f : AbHom A B) (h : IsBij f) :
    ∃ g : AbHom B A, IsBij g ∧ ∀ x, g.toFun (f.toFun x) = x := by
  choose g hg using h.2
  have l : ∀ x, g (f.toFun x) = x := fun x => h.1 _ _ (hg _)
  exact ⟨⟨g, fun x y => h.1 _ _ (by rw [hg, f.map_add, hg, hg])⟩,
    ⟨fun x y e => (hg x).symm.trans ((congrArg f.toFun e).trans (hg y)),
      fun x => ⟨_, l x⟩⟩, l⟩

lemma bijcomp {g : AbHom B C} {f : AbHom A B} (hg : IsBij g) (hf : IsBij f) :
    IsBij (comp g f) := by
  refine ⟨fun x y e => hf.1 _ _ (hg.1 _ _ e), fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hg.2 z
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨x, rfl⟩

lemma cokEq (f : AbHom A B) (x y : B.Carrier) :
    Quot.mk (CokerRel f) x = Quot.mk (CokerRel f) y ↔ CokerRel f x y := by
  have h : Equivalence (CokerRel f) := by
    constructor
    · exact fun a => ⟨A.zero, ((se a a).mpr rfl).trans (mz f).symm⟩
    · rintro a b ⟨u, hu⟩
      refine ⟨A.neg u, ?_⟩
      rw [mn, ← hu]
      exact (neg_sub a b).symm
    · rintro a b c ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨A.add u v, ?_⟩
      rw [f.map_add, ← hu, ← hv]
      exact (sub_add_sub_cancel a b c).symm
  exact ⟨fun e => @Quotient.exact _ ⟨_, h⟩ x y e, Quot.sound⟩

def transport (h : A = B) : AbHom A B :=
  ⟨abCast h, by cases h; intro x y; rfl⟩

lemma ce (h : A = B) (x : A.Carrier) : abCast h x = B.zero ↔ x = A.zero := by
  cases h; exact Iff.rfl
lemma cc (h : A = B) (k : B = C) (x : A.Carrier) :
    abCast k (abCast h x) = abCast (h.trans k) x := by cases h; cases k; rfl

variable {X Y Z : CochainCpx} {p : Int}

def bd (X : CochainCpx) (p : Int) : AbHom (X.obj (p-1)) (X.obj p) :=
  comp (transport (congrArg X.obj (by omega))) (X.d (p-1))

def cl (x : Cocycle X p) : (cohomAbGrp X p).Carrier := Quot.mk (CohomRel X p) x

lemma eqCl (x y : Cocycle X p) :
    cl x = cl y ↔ ∃ u, abSub (X.obj p) x.val y.val = (bd X p).toFun u := by
  let f := bd X p
  let t : Cohom X p → CokerQuot f :=
    Quot.lift (fun a => Quot.mk (CokerRel f) a.val) (fun _ _ h => Quot.sound h)
  exact ⟨fun h => (cokEq f _ _).mp (congrArg t h), fun h => Quot.sound (r := CohomRel X p) h⟩

lemma zeroCl (x : Cocycle X p) :
    cl x = (cohomAbGrp X p).zero ↔ ∃ u, x.val = (bd X p).toFun u := by
  let z : Cocycle X p := ⟨_, mz (X.d p)⟩
  change cl x = cl z ↔ _
  rw [eqCl]
  simp only [z, sz]

lemma bdNext (X : CochainCpx) (p : Int) (x : (X.obj (p+1)).Carrier) :
    (∃ u, x = (bd X (p+1)).toFun u) ↔ ∃ u, x = (X.d p).toFun u := by
  suffices ∀ q : Int, ∀ h : q + 1 = p + 1,
      (∃ u, x = abCast (congrArg X.obj h) ((X.d q).toFun u)) ↔
      ∃ u, x = (X.d p).toFun u from this _ (by omega : p+1-1+1 = p+1)
  intro q h
  have : q = p := by omega
  subst q
  exact Iff.rfl

lemma nextZero (x : Cocycle X (p+1)) :
    cl x = (cohomAbGrp X (p+1)).zero ↔ ∃ u, x.val = (X.d p).toFun u :=
  (zeroCl x).trans (bdNext X p _)

def push (r : CochainMap X Y) (x : Cocycle X p) : Cocycle Y p :=
  ⟨(r.f p).toFun x.val, by rw [r.comm, x.closed, mz]⟩

lemma mapZero (r : CochainMap X Y) (x : Cocycle X p) :
    (cohomMap r p).toFun (cl x) = (cohomAbGrp Y p).zero ↔
      ∃ u, (r.f p).toFun x.val = (bd Y p).toFun u := zeroCl (push r x)

lemma bdComm (r : CochainMap X Y) (u : (X.obj (p-1)).Carrier) :
    (r.f p).toFun ((bd X p).toFun u) = (bd Y p).toFun ((r.f (p-1)).toFun u) := by
  suffices ∀ q : Int, ∀ h : p-1+1 = q,
      (r.f q).toFun (abCast (congrArg X.obj h) ((X.d (p-1)).toFun u)) =
        abCast (congrArg Y.obj h) ((Y.d (p-1)).toFun ((r.f (p-1)).toFun u))
    from this p (by omega)
  intro q h
  subst q
  exact (r.comm _ _).symm

lemma dbd (X : CochainCpx) (p : Int) (u : (X.obj (p-1)).Carrier) :
    (X.d p).toFun ((bd X p).toFun u) = (X.obj (p+1)).zero := by
  suffices ∀ q : Int, ∀ h : p-1+1 = q,
      (X.d q).toFun (abCast (congrArg X.obj h) ((X.d (p-1)).toFun u)) =
        (X.obj (q+1)).zero from this p (by omega)
  intro q h
  subst q
  exact X.d_sq _ _

def adjust (x : Cocycle X p) (u : (X.obj (p-1)).Carrier) : Cocycle X p :=
  ⟨abSub _ x.val ((bd X p).toFun u), by rw [ms, x.closed, dbd, sz]⟩

lemma adjustEq (x : Cocycle X p) (u : (X.obj (p-1)).Carrier) :
    cl (adjust x u) = cl x := by
  symm
  exact (eqCl _ _).mpr ⟨u, sub_sub_cancel _ _⟩

def up (Y : CochainCpx) (p : Int) (y : (Y.obj p).Carrier) :
    (Y.obj (p+1-1)).Carrier := abCast (congrArg Y.obj (by omega)) y

lemma upBij (Y : CochainCpx) (p : Int) : Function.Bijective (up Y p) := by
  suffices ∀ q : Int, ∀ h : p = q, Function.Bijective (abCast (congrArg Y.obj h))
    from this _ (by omega : p = p+1-1)
  intro q h
  subst q
  exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

lemma bdUp (Y : CochainCpx) (p : Int) (y : (Y.obj p).Carrier) :
    (bd Y (p+1)).toFun (up Y p y) = (Y.d p).toFun y := by
  suffices ∀ q : Int, ∀ h : p = q,
      abCast (congrArg Y.obj (by omega : q+1 = p+1))
        ((Y.d q).toFun (abCast (congrArg Y.obj h) y)) = (Y.d p).toFun y
    from this (p+1-1) (by omega)
  intro q h
  subst q
  rfl

lemma coneClosed (r : CochainMap X Y) (p : Int) (x : (X.obj p).Carrier)
    (y : (Y.obj (p-1)).Carrier) :
    ((relCpx r).d p).toFun (x,y) = ((relCpx r).obj (p+1)).zero ↔
      (X.d p).toFun x = (X.obj (p+1)).zero ∧ (r.f p).toFun x = (bd Y p).toFun y := by
  change ((X.d p).toFun x, up Y p (abSub _ ((r.f p).toFun x) ((bd Y p).toFun y))) =
    ((X.obj (p+1)).zero, (Y.obj (p+1-1)).zero) ↔ _
  rw [Prod.mk.injEq, up, ce, se]

def delta (r : CochainMap X Y) (x : Cocycle Y p) : Cocycle (relCpx r) (p+1) :=
  ⟨((X.obj (p+1)).zero, up Y p x.val),
    (coneClosed _ _ _ _).mpr ⟨mz _, by rw [mz, bdUp, x.closed]⟩⟩

lemma relative (r : CochainMap X Y) (p : Int) :
    IsExactAt (cohomMap (relProjMap r) p) (cohomMap r p) ∧
    IsExactAt (cohomMap r p) (relConnect r p) ∧
    IsExactAt (relConnect r p) (cohomMap (relProjMap r) (p+1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    induction a using Quot.ind with
    | _ x =>
      exact (mapZero r (push (relProjMap r) x)).mpr
        ⟨x.val.2, ((coneClosed r p x.val.1 x.val.2).mp x.closed).2⟩
  · intro a
    induction a using Quot.ind with
    | _ x =>
      intro h
      obtain ⟨y, hy⟩ := (mapZero r x).mp h
      exact ⟨cl (X := relCpx r) (p := p) ⟨(x.val,y),
        (coneClosed r p _ _).mpr ⟨x.closed, hy⟩⟩, rfl⟩
  · intro a
    induction a using Quot.ind with
    | _ x =>
      apply (nextZero (delta r (push r x))).mpr
      refine ⟨(x.val, (Y.obj (p-1)).zero), Prod.ext x.closed.symm ?_⟩
      change up Y p ((r.f p).toFun x.val) =
        up Y p (abSub _ _ ((bd Y p).toFun (Y.obj (p-1)).zero))
      rw [mz, sz]
  · intro a
    induction a using Quot.ind with
    | _ y =>
      intro h
      obtain ⟨⟨u,v⟩, e⟩ := (nextZero (delta r y)).mp h
      have hu : (X.d p).toFun u = (X.obj (p+1)).zero := (congrArg Prod.fst e).symm
      have hv : y.val = abSub _ ((r.f p).toFun u) ((bd Y p).toFun v) :=
        (upBij Y p).1 (congrArg Prod.snd e)
      refine ⟨cl (X := X) (p := p) ⟨u,hu⟩, (eqCl (push r ⟨u,hu⟩) y).mpr ⟨v, ?_⟩⟩
      rw [hv]
      exact sub_sub_cancel _ _
  · intro a
    induction a using Quot.ind with
    | _ y => rfl
  · intro a
    induction a using Quot.ind with
    | _ x =>
      intro h
      obtain ⟨u, hu⟩ := (mapZero (relProjMap r) x).mp h
      let z := adjust x (u, (Y.obj (p+1-1-1)).zero)
      have hz : z.val.1 = (X.obj (p+1)).zero := by
        apply (se x.val.1 (((bd (relCpx r) (p+1)).toFun
          (u, (Y.obj (p+1-1-1)).zero)).1)).mpr
        exact hu.trans (bdComm (relProjMap r) (p := p+1) (u, (Y.obj (p+1-1-1)).zero)).symm
      obtain ⟨y, hy⟩ := (upBij Y p).2 z.val.2
      have hc := ((coneClosed r (p+1) z.val.1 z.val.2).mp z.closed).2
      rw [hz, mz, ← hy, bdUp] at hc
      refine ⟨cl (X := Y) (p := p) ⟨y,hc.symm⟩, Eq.trans ?_ (adjustEq x (u, (Y.obj (p+1-1-1)).zero))⟩
      apply (eqCl (delta r ⟨y,hc.symm⟩) z).mpr
      exact ⟨_, ((se _ _).mpr (Prod.ext hz.symm hy)).trans (mz _).symm⟩

section Connecting
variable (i : CochainMap X Y) (r : CochainMap Y Z)
    (hi : ∀ p, IsInj (i.f p)) (he : ∀ p, IsExactAt (i.f p) (r.f p))
    (hr : ∀ p, IsSurj (r.f p))

include hi in
lemma reflect (p : Int) (x : (X.obj p).Carrier)
    (h : (Y.d p).toFun ((i.f p).toFun x) = (Y.obj (p+1)).zero) :
    (X.d p).toFun x = (X.obj (p+1)).zero := by
  apply hi (p+1)
  rw [← i.comm, h, mz]

include hi he hr in
lemma middle (p : Int) : IsExactAt (cohomMap i p) (cohomMap r p) := by
  constructor
  · intro a
    induction a using Quot.ind with
    | _ x =>
      exact (mapZero r (push i x)).mpr
        ⟨_, ((he p).1 x.val).trans (mz (bd Z p)).symm⟩
  · intro a
    induction a using Quot.ind with
    | _ x =>
      intro e
      obtain ⟨u, hu⟩ := (mapZero r x).mp e
      obtain ⟨v, hv⟩ := hr _ u
      have hz : (r.f p).toFun (adjust x v).val = (Z.obj p).zero := by
        change (r.f p).toFun (abSub _ _ _) = _
        rw [ms, bdComm, hv, se, hu]
      obtain ⟨w, hw⟩ := (he p).2 _ hz
      have hc := reflect i hi p w (by rw [hw]; exact (adjust x v).closed)
      refine ⟨cl (X := X) (p := p) ⟨w,hc⟩, Eq.trans ?_ (adjustEq x v)⟩
      exact (eqCl (push i ⟨w,hc⟩) (adjust x v)).mpr
        ⟨_, ((se _ _).mpr hw).trans (mz _).symm⟩

def link (p : Int) (c : Cohom Z p) (d : Cohom X (p+1)) : Prop :=
  ∃ (x : Cocycle Z p) (y : (Y.obj p).Carrier) (a : Cocycle X (p+1)),
    cl x = c ∧ cl a = d ∧ (r.f p).toFun y = x.val ∧
    (i.f (p+1)).toFun a.val = (Y.d p).toFun y

include hi he hr in
lemma total (p : Int) (c : Cohom Z p) : ∃ d, link i r p c d := by
  induction c using Quot.ind with
  | _ x =>
    obtain ⟨y, hy⟩ := hr p x.val
    obtain ⟨a, ha⟩ := (he (p+1)).2 ((Y.d p).toFun y)
      (by rw [← r.comm, hy, x.closed])
    have hc := reflect i hi _ a (by rw [ha, Y.d_sq])
    exact ⟨_, x, y, ⟨a,hc⟩, rfl, rfl, hy, ha⟩

include hi he hr in
lemma uniqueLink {c d e} (h : link i r p c d) (k : link i r p c e) : d = e := by
  obtain ⟨x,y,a,rfl,rfl,hy,ha⟩ := h
  obtain ⟨u,v,b,hx,rfl,hv,hb⟩ := k
  obtain ⟨w,hw⟩ := (eqCl x u).mp hx.symm
  obtain ⟨t,ht⟩ := hr _ w
  let z := abSub _ (abSub _ y v) ((bd Y p).toFun t)
  have hz : (r.f p).toFun z = (Z.obj p).zero := by
    unfold z
    rw [ms, ms, hy, hv, bdComm, ht, se, hw]
  obtain ⟨s,hs⟩ := (he p).2 _ hz
  apply (eqCl a b).mpr
  apply (bdNext X p _).mpr
  refine ⟨s, hi _ _ _ ?_⟩
  rw [ms, ha, hb, ← i.comm, hs]
  unfold z
  rw [ms, dbd, sz, ms]

def plus (x y : Cocycle X p) : Cocycle X p :=
  ⟨(X.obj p).add x.val y.val, by rw [AbHom.map_add, x.closed, y.closed, az]⟩

lemma linkAdd {c d e f} (h : link i r p c d) (k : link i r p e f) :
    link i r p (cohomAdd Z p c e) (cohomAdd X (p+1) d f) := by
  obtain ⟨x,y,a,rfl,rfl,hy,ha⟩ := h
  obtain ⟨u,v,b,rfl,rfl,hv,hb⟩ := k
  refine ⟨plus x u, (Y.obj p).add y v, plus a b, rfl, rfl, ?_, ?_⟩
  · rw [AbHom.map_add, hy, hv]; rfl
  · dsimp only [plus]
    rw [AbHom.map_add, ha, hb, AbHom.map_add]

include hi he hr in
lemma connect (p : Int) :
    ∃ f : AbHom (cohomAbGrp Z p) (cohomAbGrp X (p+1)),
      IsExactAt f (cohomMap i (p+1)) ∧ IsExactAt (cohomMap r p) f := by
  choose g hg using total i r hi he hr p
  let f : AbHom (cohomAbGrp Z p) (cohomAbGrp X (p+1)) :=
    ⟨g, fun x y => uniqueLink i r hi he hr (hg _) (linkAdd i r (hg x) (hg y))⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c
    change (cohomMap i (p+1)).toFun (g c) = _
    obtain ⟨x,y,a,_,ha,_,h⟩ := hg c
    rw [← ha]
    exact (nextZero (push i a)).mpr ⟨y,h⟩
  · intro c
    induction c using Quot.ind with
    | _ a =>
      intro e
      obtain ⟨y,hy⟩ := (nextZero (push i a)).mp e
      change (i.f _).toFun a.val = _ at hy
      have hc : (Z.d p).toFun ((r.f p).toFun y) = (Z.obj (p+1)).zero := by
        rw [r.comm, ← hy, (he _).1]
      let x : Cocycle Z p := ⟨_,hc⟩
      exact ⟨cl x, uniqueLink i r hi he hr (hg _) ⟨x,y,a,rfl,rfl,rfl,hy⟩⟩
  · intro c
    induction c using Quot.ind with
    | _ y =>
      exact uniqueLink i r hi he hr (hg (cl (push r y)))
        ⟨push r y, y.val, ⟨_,mz _⟩,rfl,rfl,rfl,(mz _).trans y.closed.symm⟩
  · intro c h
    obtain ⟨x,y,a,hx,ha,hy,hay⟩ := hg c
    obtain ⟨w,hw⟩ := (nextZero a).mp (ha.trans h)
    let v := abSub _ y ((i.f p).toFun w)
    have hv : (Y.d p).toFun v = (Y.obj (p+1)).zero := by
      unfold v
      rw [ms, i.comm, ← hw, hay, se]
    have hrx : (r.f p).toFun v = x.val := by
      unfold v
      rw [ms, (he _).1, sz, hy]
    let b : Cocycle Y p := ⟨v,hv⟩
    exact ⟨cl b, ((eqCl (push r b) x).mpr
      ⟨_, ((se _ _).mpr hrx).trans (mz _).symm⟩).trans hx⟩

end Connecting

lemma shiftClosed (Y : CochainCpx) (p : Int) (y : (Y.obj (p-1)).Carrier) :
    ((shiftNeg1 Y).d p).toFun y = ((shiftNeg1 Y).obj (p+1)).zero ↔
      (Y.d (p-1)).toFun y = (Y.obj (p-1+1)).zero := by
  dsimp only [shiftNeg1]
  rw [ce]
  exact neg_eq_zero

lemma shiftBd (Y : CochainCpx) (p : Int) (u : (Y.obj (p-1-1)).Carrier) :
    (bd (shiftNeg1 Y) p).toFun u = (bd Y (p-1)).toFun ((Y.obj (p-1-1)).neg u) := by
  dsimp only [bd, comp, transport, shiftNeg1]
  rw [cc, mn]

lemma shiftBij (Y : CochainCpx) (p : Int) : IsBij (shiftCohomOut Y p) := by
  suffices ∀ q : Int, ∀ h : p-1 = q,
      ∀ f : AbHom (cohomAbGrp (shiftNeg1 Y) p) (cohomAbGrp Y q),
      (∀ x : Cocycle (shiftNeg1 Y) p, ∃ z : Cocycle Y q,
        z.val = abCast (congrArg Y.obj h) x.val ∧ f.toFun (cl x) = cl z) → IsBij f by
    apply this _ (by omega) _
    intro x
    have hc := (shiftClosed Y p _).mp x.closed
    have aux : ∀ q : Int, ∀ h : p-1 = q,
        (Y.d q).toFun (abCast (congrArg Y.obj h) x.val) = (Y.obj (q+1)).zero := by
      intro q h
      subst q
      exact hc
    exact ⟨⟨_,aux _ (by omega)⟩, rfl, rfl⟩
  intro q h f hf
  subst q
  constructor
  · apply inj
    intro c
    induction c using Quot.ind with
    | _ x =>
      intro e
      obtain ⟨z,hz,hf'⟩ := hf x
      obtain ⟨u,hu⟩ := (zeroCl z).mp (hf'.symm.trans e)
      apply (zeroCl x).mpr
      refine ⟨(Y.obj (p-1-1)).neg u, ?_⟩
      rw [shiftBd, nn]
      exact hz.symm.trans hu
  · intro c
    induction c using Quot.ind with
    | _ z =>
      let x : Cocycle (shiftNeg1 Y) p := ⟨z.val,(shiftClosed Y p _).mpr z.closed⟩
      obtain ⟨w,hw,he⟩ := hf x
      exact ⟨cl x, he.trans ((eqCl w z).mpr ⟨_, ((se _ _).mpr hw).trans (mz _).symm⟩)⟩

lemma gysin (S : LogSES) (p : Int) :
    ∃ g : AbHom (cohomAbGrp S.CD (p-2)) (cohomAbGrp S.CX p),
      IsExactAt g (cohomMap S.iota p) ∧
      ∀ q : Int, ∀ h : q+1 = p, ∀ c : Cohom (shiftNeg1 S.CD) q,
        g.toFun (abCast (congrArg (fun n => cohomAbGrp S.CD (n-2)) h)
          ((shiftCohomOut S.CD q).toFun c)) = (cohomAbGrp S.CX p).zero ↔
          ∃ z, (cohomMap S.res q).toFun z = c := by
  obtain ⟨n, rfl⟩ : ∃ n : Int, p = n+1 := ⟨p-1, by omega⟩
  obtain ⟨f, hf, he⟩ := connect S.iota S.res S.iota_inj S.exact_mid S.res_surj n
  obtain ⟨t, ht, hl⟩ := inverse _ (shiftBij S.CD n)
  refine ⟨comp f t, ⟨fun x => hf.1 _, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hf.2 y hy
    obtain ⟨w, rfl⟩ := ht.2 x
    exact ⟨w,rfl⟩
  · intro q h c
    have : q = n := by omega
    subst q
    change f.toFun (t.toFun ((shiftCohomOut S.CD n).toFun c)) = _ ↔ _
    erw [hl c]
    exact ⟨he.2 c, by rintro ⟨z, rfl⟩; exact he.1 z⟩

section Square
variable (f : AbHom A B) (g : AbHom C D) (u : AbHom A C) (v : AbHom B D)
    (hu : IsBij u) (hv : IsBij v)
    (h : ∀ a, v.toFun (f.toFun a) = g.toFun (u.toFun a))
include hu hv h

lemma kerIso : ∃ k : KerSub f → KerSub g, Function.Bijective k := by
  let k : KerSub f → KerSub g := fun a => ⟨u.toFun a.val,
    by rw [← h, a.property, mz]⟩
  refine ⟨k, fun x y e => Subtype.ext (hu.1 _ _ (congrArg Subtype.val e)), ?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x, rfl⟩ := hu.2 y
  have hx : f.toFun x = B.zero := hv.1 _ _ ((h x).trans (hy.trans (mz v).symm))
  exact ⟨⟨x,hx⟩,rfl⟩

lemma cokIso : ∃ k : CokerQuot f → CokerQuot g, Function.Bijective k := by
  have eqv (x y : B.Carrier) : CokerRel f x y ↔ CokerRel g (v.toFun x) (v.toFun y) := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨u.toFun a, by rw [← ms, ha, h]⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, rfl⟩ := hu.2 a
      exact ⟨b, hv.1 _ _ (by rw [ms, h, ha])⟩
  let k : CokerQuot f → CokerQuot g := Quot.lift
    (fun x => Quot.mk (CokerRel g) (v.toFun x))
    (fun x y e => Quot.sound ((eqv x y).mp e))
  refine ⟨k, ?_, ?_⟩
  · intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact fun e => Quot.sound ((eqv x y).mpr ((cokEq g _ _).mp e))
  · intro a
    induction a using Quot.ind with | _ y =>
    obtain ⟨x, rfl⟩ := hv.2 y
    exact ⟨Quot.mk _ x,rfl⟩

end Square

lemma five {E A' B' C' D' E' : AbGrp}
    {a : AbHom A B} {b : AbHom B C} {c : AbHom C D} {d : AbHom D E}
    {a' : AbHom A' B'} {b' : AbHom B' C'} {c' : AbHom C' D'} {d' : AbHom D' E'}
    {s : AbHom A A'} {t : AbHom B B'} (l : AbHom C C') {u : AbHom D D'} {v : AbHom E E'}
    (h₁ : IsExactAt a b) (h₂ : IsExactAt b c) (h₃ : IsExactAt c d)
    (k₁ : IsExactAt a' b') (k₂ : IsExactAt b' c') (k₃ : IsExactAt c' d')
    (hs : IsBij s) (ht : IsBij t) (hu : IsBij u) (hv : IsBij v)
    (ha : ∀ x, t.toFun (a.toFun x) = a'.toFun (s.toFun x))
    (hb : ∀ x, l.toFun (b.toFun x) = b'.toFun (t.toFun x))
    (hc : ∀ x, c'.toFun (l.toFun x) = u.toFun (c.toFun x))
    (hd : ∀ x, v.toFun (d.toFun x) = d'.toFun (u.toFun x)) : IsBij l := by
  constructor
  · apply inj
    intro x hx
    have hz : c.toFun x = D.zero := hu.1 _ _ (by rw [← hc, hx, mz, mz])
    obtain ⟨y,rfl⟩ := h₂.2 x hz
    obtain ⟨z,hz'⟩ := k₁.2 _ ((hb y).symm.trans hx)
    obtain ⟨w,rfl⟩ := hs.2 z
    rw [← ht.1 _ _ ((ha w).trans hz'), h₁.1]
  · intro x
    obtain ⟨y,hy⟩ := hu.2 (c'.toFun x)
    have hz : d.toFun y = E.zero := hv.1 _ _ (by rw [hd, hy, k₃.1, mz])
    obtain ⟨z,rfl⟩ := h₃.2 y hz
    obtain ⟨w, hw⟩ := k₂.2 (abSub _ x (l.toFun z)) (by rw [ms, hc, hy, se])
    obtain ⟨m,rfl⟩ := ht.2 w
    refine ⟨C.add (b.toFun m) z, ?_⟩
    rw [l.map_add, hb, hw]
    exact sub_add_cancel _ _

section Forms
variable (F : CharZeroField)

lemma cancelNat (n : Nat) (hn : n ≠ 0) (a : F.K) :
    F.mul (fieldNatCast F n) (F.mul (F.inv (fieldNatCast F n)) a) = a := by
  have eq : fieldNatCast F n = Nat.rec F.zero (fun _ x => F.add x F.one) n := by
    clear hn
    induction n with
    | zero => rfl
    | succ k ih => rw [fieldNatCast, ih]
  rw [← F.mul_assoc, F.mul_inv_cancel _ (eq ▸ F.char_zero n hn), F.one_mul]

lemma mulzero (a : F.K) : F.mul a F.zero = F.zero :=
  mz (A := fieldAbGrp F) (B := fieldAbGrp F) ⟨F.mul a,F.mul_add a⟩

lemma constant (l : List F.K) (k : Nat) (hk : k ≠ 0)
    (h : PolyEq F (polyDerivAux F k l) []) (n : Nat) : listCoeff F l n = F.zero := by
  induction l generalizing k n with
  | nil => rw [listCoeff]
  | cons a l ih =>
    cases n with
    | zero =>
      have e : F.mul (fieldNatCast F k) a = F.zero := h 0
      rw [listCoeff, ← cancelNat F k hk a, ← F.mul_assoc, F.mul_comm (fieldNatCast F k),
        F.mul_assoc, e, mulzero]
    | succ n =>
      exact ih (k+1) (by omega) (fun m => h (m+1)) n

lemma integrate (l : List F.K) (k : Nat) (hk : k ≠ 0) :
    ∃ a b : List F.K, polyDerivAux F k a = l ∧ laurentNegDerivAux F k b = l := by
  induction l generalizing k with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons x l ih =>
    obtain ⟨a,b,ha,hb⟩ := ih (k+1) (by omega)
    let t := F.inv (fieldNatCast F k)
    refine ⟨F.mul t x :: a, F.mul t (F.neg x) :: b, ?_, ?_⟩
    · rw [polyDerivAux, ha, cancelNat F k hk]
    · rw [laurentNegDerivAux, hb, cancelNat F k hk]
      exact congrArg (fun y => y :: l) (nn (A := fieldAbGrp F) x)

lemma primitive (l : List F.K) : ∃ a, polyDeriv F a = l := by
  obtain ⟨a,_,ha,_⟩ := integrate F l 1 (by decide)
  exact ⟨F.zero :: a, ha⟩

lemma laurent (w : Laurent F) (h : laurentRes0 F w = F.zero) :
    ∃ f, LaurentEq F (laurentDeriv F f) w := by
  obtain ⟨a,ha⟩ := primitive F w.pos
  obtain ⟨_,b,_,hb⟩ := integrate F w.neg.tail 1 (by decide)
  refine ⟨⟨a,b⟩, fun n => congrArg (fun l => listCoeff F l n) ha, ?_⟩
  intro n
  change listCoeff F (F.zero :: laurentNegDerivAux F 1 b) n = _
  rw [hb]
  cases n with
  | zero => exact h.symm
  | succ n =>
    rw [listCoeff]
    cases w.neg <;> rfl

end Forms

section Model
variable (F : CharZeroField)

lemma param (X : CochainCpx) (p : Int) (e : F.K → Cocycle X p)
    (add : ∀ a b, (e (F.add a b)).val = (X.obj p).add (e a).val (e b).val)
    (ker : ∀ a u, (e a).val = (bd X p).toFun u → a = F.zero)
    (sur : ∀ x : Cocycle X p, ∃ a, cl (e a) = cl x) :
    ∃ f : AbHom (fieldAbGrp F) (cohomAbGrp X p), IsBij f := by
  let f : AbHom (fieldAbGrp F) (cohomAbGrp X p) :=
    ⟨fun a => cl (e a), fun a b => (eqCl (e (F.add a b)) (plus (e a) (e b))).mpr
      ⟨_, ((se _ _).mpr (add a b)).trans (mz _).symm⟩⟩
  refine ⟨f, inj f ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu⟩ := (zeroCl (e a)).mp ha
    exact ker a u hu
  · intro x
    induction x using Quot.ind with | _ z => exact sur z

abbrev R := relCpx (p1ResMap F)
abbrev L := (p1LogSES F).CLog

lemma rel0 (x : Cohom (R F) 0) : x = cohomZero (R F) 0 := by
  induction x using Quot.ind with
  | _ z =>
    have h := ((coneClosed (p1ResMap F) 0 z.val.1 z.val.2).mp z.closed).2
    have e : z.val.1 = F.zero := congrArg Prod.fst h
    exact (zeroCl z).mpr ⟨_, (show z.val = ((R F).obj 0).zero from
      Prod.ext e rfl).trans (mz _).symm⟩

lemma log2 (x : Cohom (L F) 2) : x = cohomZero (L F) 2 := by
  induction x using Quot.ind with
  | _ z =>
    exact (zeroCl z).mpr ⟨(F.zero,z.val), (F.zero_add z.val).symm⟩

lemma log0 : ∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (L F) 0), IsBij f :=
  param F _ _ (fun x => ⟨x,rfl⟩) (fun _ _ => rfl) (fun _ _ h => h)
    (fun z => ⟨z.val,rfl⟩)

lemma rel2 : ∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (R F) 2), IsBij f :=
  param F _ _ (fun x => ⟨(x,()),rfl⟩) (fun _ _ => rfl)
    (fun _ _ h => congrArg Prod.fst h) (fun z => ⟨z.val.1,rfl⟩)

lemma log1 : ∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (L F) 1), IsBij f := by
  let e : F.K → Cocycle (L F) 1 := fun x => ⟨(F.neg x,x),F.add_left_neg x⟩
  apply param F _ _ e
  · intro a b
    exact Prod.ext (neg_add (α := (fieldAbGrp F).Carrier) a b) rfl
  · exact fun _ _ h => congrArg Prod.snd h
  · intro z
    have hz : F.neg z.val.2 = z.val.1 :=
      neg_eq_of_add_eq_zero_left (G := (fieldAbGrp F).Carrier) z.closed
    have he : (e z.val.2).val = z.val := by
      apply Prod.ext
      · exact hz
      · rfl
    exact ⟨z.val.2, (eqCl _ _).mpr ⟨_, ((se _ _).mpr he).trans (mz _).symm⟩⟩

lemma rel1 : ∃ f : AbHom (fieldAbGrp F) (cohomAbGrp (R F) 1), IsBij f := by
  let e : F.K → Cocycle (R F) 1 := fun x => ⟨((),x,F.zero),rfl⟩
  apply param F _ _ e
  · intro a b
    exact Prod.ext rfl (Prod.ext rfl (F.zero_add _).symm)
  · intro a u h
    have t : a = F.zero := by
      have h' : (a,F.zero) = (F.add u.1 (F.neg F.zero), F.add u.1 (F.neg F.zero)) :=
        congrArg Prod.snd h
      exact (congrArg Prod.fst h').trans (congrArg Prod.snd h').symm
    exact t
  · intro z
    let x : (fieldAbGrp F).Carrier := z.val.2.1
    let y : (fieldAbGrp F).Carrier := z.val.2.2
    refine ⟨abSub _ x y, Eq.symm ((eqCl z _).mpr ⟨(y,()), ?_⟩)⟩
    exact Prod.ext rfl (Prod.ext ((sub_sub_cancel x y).trans (sub_zero y).symm) rfl)

end Model

end DeRham

open DeRham

theorem OMA.solution : type_of% @OMA.S_mo_132710.main := by
  refine ⟨⟨fun {_ _} r p => relative r p, ?_⟩, ?_, ?_, ?_⟩
  · intro S
    choose g hg using gysin S
    exact ⟨g, fun p => ⟨(hg p).1,
      middle S.iota S.res S.iota_inj S.exact_mid S.res_surj p,
      (hg (p+1)).2 p rfl⟩⟩
  · intro F D
    constructor
    · obtain ⟨k,hk⟩ := kerIso _ _ _ _ D.pdX_cur_bij D.pdD_cur_bij D.adj_cur
      obtain ⟨c,hc⟩ := cokIso _ _ _ _ D.pdX_prev_bij D.pdD_prev_bij D.adj_prev
      exact ⟨k,c,fun _ _ h => hk.1 h,hk.2,fun _ _ h => hc.1 h,hc.2⟩
    · intro l h k
      exact five l.hom D.rel_ex1 D.rel_ex2 D.rel_ex3 D.dual_gys_ex1 D.dual_gys_ex2
        D.dual_gys_ex3 D.pdX_prev_bij D.pdD_prev_bij D.pdX_cur_bij D.pdD_cur_bij
        D.adj_prev h k D.adj_cur
  · intro F
    refine ⟨?_, ?_, fun _ => rfl, laurent F, ⟨⟨[],[F.one]⟩, F.zero_ne_one.symm, ?_⟩⟩
    · rintro (_ | ⟨a,l⟩) h n
      · rfl
      · exact constant F l 1 (by decide) h n
    · intro w
      obtain ⟨a,ha⟩ := primitive F w
      exact ⟨a, fun n => congrArg (fun l => listCoeff F l n) ha⟩
    · rintro ⟨f,h⟩
      exact F.zero_ne_one (h.2 0)
  · intro F
    obtain ⟨a,ha⟩ := log0 F
    obtain ⟨b,hb⟩ := rel2 F
    refine ⟨rel0 F, ⟨a,ha⟩, ?_, ⟨b,hb⟩, log2 F, ?_, ?_⟩
    · rintro ⟨f,hf⟩
      obtain ⟨x,hx⟩ := hf (a.toFun F.zero)
      obtain ⟨y,hy⟩ := hf (a.toFun F.one)
      exact F.zero_ne_one (ha.1 _ _ (hx.symm.trans
        ((congrArg f ((rel0 F x).trans (rel0 F y).symm)).trans hy)))
    · rintro ⟨f,hf⟩
      exact F.zero_ne_one (hb.1 _ _ (hf _ _
        ((log2 F _).trans (log2 F _).symm)))
    · obtain ⟨c,hc⟩ := log1 F
      obtain ⟨d,hd⟩ := rel1 F
      obtain ⟨u,hu,_⟩ := inverse d hd
      obtain ⟨v,hv,_⟩ := inverse b hb
      exact ⟨zeroAbHom _ _, comp c u, comp a v,
        ⟨fun x y _ => (rel0 F x).trans (rel0 F y).symm,
          fun y => ⟨cohomZero _ _, (log2 F y).symm⟩⟩,
        bijcomp hc hu, bijcomp ha hv⟩
