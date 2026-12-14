import OMAStatements.S_mo_286001
import Mathlib.Tactic.Basic

open OMA.S_mo_286001
namespace Satz

variable {G H : Type} {n : Nat} {A : AbGrpStruct G} {B : AbGrpStruct H}

lemma right (A : AbGrpStruct G) (x : G) : A.mul x A.one = x := by
  rw [A.mul_comm, A.one_mul]

lemma cancel (A : AbGrpStruct G) (x : G) : A.mul x (A.inv x) = A.one := by
  rw [A.mul_comm, A.inv_mul_cancel]

lemma solveInv (A : AbGrpStruct G) {x y : G} (h : A.mul x y = A.one) :
    x = A.inv y := by
  rw [← right A x, ← cancel A y, ← A.mul_assoc, h, A.one_mul]

lemma io (A : AbGrpStruct G) : A.inv A.one = A.one :=
  (solveInv A (A.one_mul _)).symm

lemma swap (A : AbGrpStruct G) (x y z w : G) :
    A.mul (A.mul x y) (A.mul z w) = A.mul (A.mul x z) (A.mul y w) := by
  rw [A.mul_assoc, ← A.mul_assoc y, A.mul_comm y z, A.mul_assoc, A.mul_assoc]

lemma im (A : AbGrpStruct G) (x y : G) :
    A.inv (A.mul x y) = A.mul (A.inv x) (A.inv y) := by
  symm
  apply solveInv
  rw [swap, A.inv_mul_cancel, A.inv_mul_cancel, A.one_mul]

lemma mo (f : AbHom A B) : f.toFun A.one = B.one := by
  have h := f.map_mul A.one A.one
  rw [A.one_mul] at h
  have e := congrArg (B.mul (B.inv (f.toFun A.one))) h
  rw [← B.mul_assoc, B.inv_mul_cancel, B.one_mul] at e
  exact e.symm

lemma mi (f : AbHom A B) (x : G) : f.toFun (A.inv x) = B.inv (f.toFun x) := by
  apply solveInv
  rw [← f.map_mul, A.inv_mul_cancel, mo]

lemma diff (A : AbGrpStruct G) (x y : G) :
    A.mul x (A.inv y) = A.one ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun z => A.mul z y) h
    rwa [A.mul_assoc, A.inv_mul_cancel, right, A.one_mul] at e
  · rintro rfl
    exact cancel A _

def delta (s : CyclicAct n A) : AbHom A A where
  toFun x := A.mul (s.sigma.toFun x) (A.inv x)
  map_mul x y := by rw [s.sigma.map_mul, im, swap]

def norm (s : CyclicAct n A) : AbHom A A where
  toFun := normMap s
  map_mul x y := by
    have it (k : Nat) : iterFun s.sigma.toFun k (A.mul x y) =
        A.mul (iterFun s.sigma.toFun k x) (iterFun s.sigma.toFun k y) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterFun, ih, s.sigma.map_mul]; rfl
    suffices ∀ k, normMapAux s k (A.mul x y) =
        A.mul (normMapAux s k x) (normMapAux s k y) from this n
    intro k
    induction k with
    | zero => exact (A.one_mul _).symm
    | succ k ih => simp only [normMapAux, ih, it]; exact swap A _ _ _ _

lemma tel (s : CyclicAct n A) (x : G) : IsCocycle s ((delta s).toFun x) := by
  have it (k : Nat) : iterFun s.sigma.toFun k ((delta s).toFun x) =
      A.mul (iterFun s.sigma.toFun (k+1) x) (A.inv (iterFun s.sigma.toFun k x)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterFun, ih, s.sigma.map_mul, mi]; rfl
  have aux (k : Nat) : normMapAux s k ((delta s).toFun x) =
      A.mul (iterFun s.sigma.toFun k x) (A.inv x) := by
    induction k with
    | zero => exact (cancel A x).symm
    | succ k ih =>
      rw [normMapAux, ih, it, A.mul_comm (iterFun _ (k+1) x), swap, cancel, A.one_mul, A.mul_comm]
  unfold IsCocycle normMap
  rw [aux, s.sigma_pow_n, cancel]

def ker (f : AbHom A B) : AbGrpStruct {x // f.toFun x = B.one} where
  mul x y := ⟨A.mul x.val y.val, by rw [f.map_mul, x.property, y.property, B.one_mul]⟩
  one := ⟨A.one, mo f⟩
  inv x := ⟨A.inv x.val, by rw [mi, x.property, io]⟩
  mul_assoc _ _ _ := Subtype.ext (A.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (A.one_mul _)
  mul_comm _ _ := Subtype.ext (A.mul_comm _ _)
  inv_mul_cancel _ := Subtype.ext (A.inv_mul_cancel _)

structure Closed (B : AbGrpStruct H) (P : H → Prop) : Prop where
  one : P B.one
  mul : ∀ {x y}, P x → P y → P (B.mul x y)
  inv : ∀ {x}, P x → P (B.inv x)

variable {P : H → Prop} {r : G → G → Prop}

structure Modulo (f : AbHom A B) (P : H → Prop) (r : G → G → Prop) : Prop where
  closed : Closed B P
  rel : ∀ x y, r x y ↔ P (f.toFun (A.mul x (A.inv y)))

variable {f : AbHom A B} (m : Modulo f P r)
include m

lemma reflR (x : G) : r x x := by
  rw [m.rel, cancel, mo]
  exact m.closed.one

lemma symR {x y : G} (h : r x y) : r y x := by
  have e := m.closed.inv ((m.rel _ _).mp h)
  rw [← mi, im, ← solveInv A (cancel A y), A.mul_comm] at e
  exact (m.rel _ _).mpr e

lemma transR {x y z : G} (h : r x y) (j : r y z) : r x z := by
  have e := m.closed.mul ((m.rel _ _).mp h) ((m.rel _ _).mp j)
  rw [← f.map_mul, A.mul_assoc, ← A.mul_assoc (A.inv y), A.inv_mul_cancel, A.one_mul] at e
  exact (m.rel _ _).mpr e

lemma exactR {x y : G} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let t : Quot r → Prop := Quot.lift (r x) (by
    intro a b hab
    exact propext ⟨fun u => transR m u hab, fun u => transR m u (symR m hab)⟩)
  have e : t (Quot.mk r x) := reflR m x
  rw [h] at e
  exact e

lemma prodR {x y a b : G} (h : r x y) (j : r a b) : r (A.mul x a) (A.mul y b) := by
  rw [m.rel, im, swap, f.map_mul]
  exact m.closed.mul ((m.rel _ _).mp h) ((m.rel _ _).mp j)

lemma invR {x y : G} (h : r x y) : r (A.inv x) (A.inv y) := by
  rw [m.rel, ← im, mi]
  exact m.closed.inv ((m.rel _ _).mp h)

omit m in
def quotient (d : Modulo f P r) : AbGrpStruct (Quot r) where
  mul := Quot.lift (fun x => Quot.lift (fun y => Quot.mk r (A.mul x y))
    (fun _ _ h => Quot.sound (prodR d (reflR d x) h))) (by
      intro x y h
      funext q
      induction q using Quot.ind with
      | _ a => exact Quot.sound (prodR d h (reflR d a)))
  one := Quot.mk r A.one
  inv := Quot.lift (fun x => Quot.mk r (A.inv x)) (fun _ _ h => Quot.sound (invR d h))
  mul_assoc := by
    intro x y z
    induction x using Quot.ind
    induction y using Quot.ind
    induction z using Quot.ind
    exact congrArg (Quot.mk r) (A.mul_assoc _ _ _)
  one_mul := by
    intro x
    induction x using Quot.ind
    exact congrArg (Quot.mk r) (A.one_mul _)
  mul_comm := by
    intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact congrArg (Quot.mk r) (A.mul_comm _ _)
  inv_mul_cancel := by
    intro x
    induction x using Quot.ind
    exact congrArg (Quot.mk r) (A.inv_mul_cancel _)

omit m

def inc (f : AbHom A B) : AbHom (ker f) A := ⟨Subtype.val, fun _ _ => rfl⟩

lemma imageClosed (f : AbHom A B) : Closed B (fun y => ∃ x, y = f.toFun x) where
  one := ⟨_, (mo f).symm⟩
  mul := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, (f.map_mul x y).symm⟩
  inv := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (mi f x).symm⟩

lemma coh (s : CyclicAct n A) : Modulo (inc (norm s)) (IsCoboundary s) (H1Rel s) :=
  ⟨imageClosed (delta s), fun _ _ => Iff.rfl⟩

variable (E : UnramifiedCyclicExtData n)

def units : AbGrpStruct (UnitL E) := ker E.princL

lemma iterVal (g : UnitL E → UnitL E)
    (h : ∀ u, (g u).val = E.actL.sigma.toFun u.val) (u : UnitL E) (k : Nat) :
    (iterFun g k u).val = iterFun E.actL.sigma.toFun k u.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFun, h, ih]; rfl

def act : CyclicAct n (units E) where
  sigma := {
    toFun := fun u => ⟨E.actL.sigma.toFun u.val, by
      rw [E.princL_equiv, u.property, mo]⟩
    map_mul := fun _ _ => Subtype.ext (E.actL.sigma.map_mul _ _) }
  sigma_pow_n := by
    intro u
    apply Subtype.ext
    refine Eq.trans ?_ (E.actL.sigma_pow_n u.val)
    exact iterVal E _ (fun _ => rfl) u n

lemma normVal (u : UnitL E) :
    (normMap (act E) u).val = normMap E.actL u.val := by
  have it (k : Nat) : (iterFun (act E).sigma.toFun k u).val =
      iterFun E.actL.sigma.toFun k u.val := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg E.actL.sigma.toFun ih
  suffices ∀ k, (normMapAux (act E) k u).val = normMapAux E.actL k u.val from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg₂ E.Lmul.mul ih (it k)

def ident (A : AbGrpStruct G) : AbHom A A := ⟨id, fun _ _ => rfl⟩

lemma upstairs : Modulo (ident E.IL) (fun y => ∃ x, y = E.princL.toFun x) (ClLRel E) :=
  ⟨imageClosed E.princL, fun _ _ => Iff.rfl⟩

lemma downstairs : Modulo E.extI
    (fun y => ∃ x, E.actL.sigma.toFun x = x ∧ y = E.princL.toFun x) (ClKRel E) where
  rel _ _ := Iff.rfl
  closed := {
    one := ⟨_, mo E.actL.sigma, (mo E.princL).symm⟩
    mul := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨E.Lmul.mul x y, by rw [E.actL.sigma.map_mul, hx, hy], (E.princL.map_mul _ _).symm⟩
    inv := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨E.Lmul.inv x, by rw [mi, hx], (mi _ _).symm⟩ }

def extend : ClK E → ClL E :=
  Quot.lift (fun a => Quot.mk (ClLRel E) (E.extI.toFun a)) (by
    rintro a b ⟨x, _, h⟩
    apply Quot.sound
    rw [E.extI.map_mul, mi] at h
    exact ⟨x, h⟩)

def Pair (a : E.IkCarrier) (u : UnitL E) : Prop :=
  ∃ x, E.extI.toFun a = E.princL.toFun x ∧ u.val = (delta E.actL).toFun x

lemma test {a : E.IkCarrier} {u : UnitL E} (p : Pair E a u) :
    IsPrincipalK E a ↔ IsCoboundary (act E) u := by
  obtain ⟨x, hx, hu⟩ := p
  constructor
  · rintro ⟨y, hy, e⟩
    have d : (delta E.actL).toFun y = E.Lmul.one := (diff _ _ _).mpr hy
    let v : UnitL E := ⟨E.Lmul.mul x (E.Lmul.inv y), by
      rw [E.princL.map_mul, mi, ← hx, ← e, cancel]⟩
    refine ⟨v, Subtype.ext ?_⟩
    change u.val = (delta E.actL).toFun (E.Lmul.mul x (E.Lmul.inv y))
    rw [(delta _).map_mul, mi, d, io, right, hu]
  · rintro ⟨v, hv⟩
    have e : (delta E.actL).toFun x = (delta E.actL).toFun v.val :=
      hu.symm.trans (congrArg Subtype.val hv)
    refine ⟨E.Lmul.mul x (E.Lmul.inv v.val), ?_, ?_⟩
    · apply (diff _ _ _).mp
      change (delta E.actL).toFun _ = _
      rw [(delta _).map_mul, mi, e, cancel]
    · rw [E.princL.map_mul, mi, v.property, io, right, hx]

lemma comparePair {a b : E.IkCarrier} {u v : Cocycle (act E)}
    (p : Pair E a u.val) (q : Pair E b v.val) :
    Quot.mk (ClKRel E) a = Quot.mk (ClKRel E) b ↔
    Quot.mk (H1Rel (act E)) u = Quot.mk (H1Rel (act E)) v := by
  obtain ⟨x, hx, hu⟩ := p
  obtain ⟨y, hy, hv⟩ := q
  have t : ClKRel E a b ↔ H1Rel (act E) u v := by
    apply test E (a := E.Ik.mul a (E.Ik.inv b)) (u := (units E).mul u.val ((units E).inv v.val))
    refine ⟨E.Lmul.mul x (E.Lmul.inv y), ?_, ?_⟩
    · rw [E.extI.map_mul, mi, hx, hy, E.princL.map_mul, mi]
    · rw [(delta _).map_mul, mi, ← hu, ← hv]; rfl
  exact ⟨fun h => Quot.sound (t.mp (exactR (downstairs E) h)),
    fun h => Quot.sound (t.mpr (exactR (coh (act E)) h))⟩

def graph (c : ClK E) (h : H1 (act E)) : Prop :=
  ∃ (a : E.IkCarrier) (u : Cocycle (act E)), Pair E a u.val ∧
    Quot.mk (ClKRel E) a = c ∧ Quot.mk (H1Rel (act E)) u = h

lemma descend (h90 : SatisfiesHilbert90 E) (u : Cocycle (act E)) :
    ∃ a, Pair E a u.val := by
  have hc : IsCocycle E.actL u.val.val :=
    (normVal E u.val).symm.trans (congrArg Subtype.val u.property)
  obtain ⟨x, hx⟩ := h90 _ hc
  have e := u.val.property
  rw [hx, E.princL.map_mul, mi, E.princL_equiv] at e
  obtain ⟨a, ha⟩ := E.unramified _ ((diff _ _ _).mp e)
  exact ⟨a, x, ha, hx⟩

lemma support (c : ClK E) : (∃ h, graph E c h) ↔
    extend E c = Quot.mk (ClLRel E) E.IL.one := by
  constructor
  · rintro ⟨_, a, u, ⟨x, hx, _⟩, rfl, rfl⟩
    apply Quot.sound
    refine ⟨x, ?_⟩
    rw [io, right, hx]
  · induction c using Quot.ind with
    | _ a =>
      intro h
      have j : ClLRel E (E.extI.toFun a) E.IL.one := exactR (upstairs E) h
      obtain ⟨x, hx⟩ := j
      rw [io, right] at hx
      let u : UnitL E := ⟨(delta E.actL).toFun x, by
        change E.princL.toFun (E.Lmul.mul _ _) = _
        rw [E.princL.map_mul, mi, E.princL_equiv, ← hx, E.extI_inv, cancel]⟩
      have hu : IsCocycle (act E) u := Subtype.ext ((normVal E u).trans (tel E.actL x))
      exact ⟨_, a, ⟨u, hu⟩, ⟨x, hx, rfl⟩, rfl, rfl⟩

def parity (u : Cocycle intSignAct) : Bool := decide (u.val % 2 = 1)

def encode : H1 intSignAct → Bool :=
  Quot.lift parity (by
    rintro u v ⟨b, hb⟩
    change u.val + -v.val = -b + -b at hb
    unfold parity
    have e : u.val % 2 = v.val % 2 := by omega
    rw [e])

def rep (z : Int) : Cocycle intSignAct :=
  ⟨z, by change 0 + z + -z = 0; omega⟩

def decode (b : Bool) : H1 intSignAct :=
  Quot.mk _ (rep (if b then 1 else 0))

lemma round (h : H1 intSignAct) : decode (encode h) = h := by
  induction h using Quot.ind with
  | _ u =>
    apply Quot.sound
    refine ⟨u.val / 2, ?_⟩
    change (if parity u then (1 : Int) else 0) + -u.val = -(u.val / 2) + -(u.val / 2)
    simp only [parity, decide_eq_true_eq]
    split <;> omega

lemma back (b : Bool) : encode (decode b) = b := by cases b <;> rfl

end Satz

open Satz

theorem OMA.solution : type_of% @OMA.S_mo_286001.main := by
  refine ⟨?_, ?_, encode, decode, round, back, ?_⟩
  · intro n G A s
    refine ⟨(norm s).map_mul, ?_, quotient (coh s), (ker (norm s)).one, rfl, rfl, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact tel s x
    · exact fun x y => ⟨(ker (norm s)).mul x y, rfl, rfl⟩
  · intro n E h90
    refine ⟨units E, act E, quotient (coh (act E)), (quotient (downstairs E)).mul,
      extend E, graph E, fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, support E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro c _ _ ⟨a, u, p, ha, rfl⟩ ⟨b, v, q, hb, rfl⟩
      exact (comparePair E p q).mp (ha.trans hb.symm)
    · rintro _ _ h ⟨a, u, p, rfl, hu⟩ ⟨b, v, q, rfl, hv⟩
      exact (comparePair E p q).mpr (hu.trans hv.symm)
    · intro h
      induction h using Quot.ind with
      | _ u =>
        obtain ⟨a, p⟩ := descend E h90 u
        exact ⟨_, a, u, p, rfl, rfl⟩
    · rintro _ _ _ _ ⟨a, u, ⟨x, hx, hu⟩, rfl, rfl⟩ ⟨b, v, ⟨y, hy, hv⟩, rfl, rfl⟩
      refine ⟨E.Ik.mul a b, (ker (norm (act E))).mul u v,
        ⟨E.Lmul.mul x y, ?_, ?_⟩, rfl, rfl⟩
      · rw [E.extI.map_mul, hx, hy, E.princL.map_mul]
      · rw [(delta _).map_mul, ← hu, ← hv]; rfl
    · exact ⟨E.Ik.one, (ker (norm (act E))).one,
        ⟨E.Lmul.one, (mo E.extI).trans (mo E.princL).symm, (mo (delta E.actL)).symm⟩, rfl, rfl⟩
    · intro u hu hn
      obtain ⟨a, p⟩ := descend E h90 ⟨u, hu⟩
      refine ⟨a, fun j => hn ((test E p).mp j), ?_⟩
      obtain ⟨x, hx, _⟩ := p
      exact ⟨x, hx⟩
  · intro h
    have e := congrArg encode h
    rw [back, back] at e
    contradiction
