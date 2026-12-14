import OMAStatements.S_mo_461939
import Mathlib.Algebra.Ring.Int.Defs

namespace Infinitesimal
open OMA.S_mo_461939

variable (A : CRing)

lemma az (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

lemma mz (x : A.carrier) : A.mul x A.zero = A.zero := by
  have h := A.left_distrib x A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (A.add (A.neg (A.mul x A.zero))) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at e
  exact e.symm

lemma zm (x : A.carrier) : A.mul A.zero x = A.zero := by
  rw [A.mul_comm, mz]

lemma rd (x y z : A.carrier) :
    A.mul (A.add x y) z = A.add (A.mul x z) (A.mul y z) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm z x, A.mul_comm z y]

lemma swap (x y z : A.carrier) :
    A.add x (A.add y z) = A.add y (A.add x z) := by
  rw [← A.add_assoc, A.add_comm x y, A.add_assoc]

def dual : CRing where
  carrier := A.carrier × A.carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add x y := (A.add x.1 y.1, A.add x.2 y.2)
  neg x := (A.neg x.1, A.neg x.2)
  mul x y := (A.mul x.1 y.1, A.add (A.mul x.1 y.2) (A.mul x.2 y.1))
  add_assoc := by intros; simp only [A.add_assoc]
  zero_add := by intros; simp only [A.zero_add]
  add_comm := by
    intro x y
    exact Prod.ext (A.add_comm _ _) (A.add_comm _ _)
  add_left_neg := by intros; simp only [A.add_left_neg]
  mul_assoc := by intros; simp only [rd, A.left_distrib, A.mul_assoc, A.add_assoc]
  one_mul := by intros; simp only [A.one_mul, zm, az]
  mul_comm := by
    intro x y
    apply Prod.ext (A.mul_comm _ _)
    dsimp
    rw [A.add_comm, A.mul_comm x.2, A.mul_comm x.1]
  left_distrib := by
    intros
    simp only [A.left_distrib, A.add_assoc, swap A]

def inc : OMA.S_mo_461939.RingHom A (dual A) where
  toFun x := (x, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add := by intros; simp only [dual, A.zero_add]
  map_mul := by intros; simp only [dual, mz, zm, A.zero_add]

def eps : D (dual A) :=
  ⟨(A.zero, A.one), by simp only [dual, mz, zm, A.zero_add]⟩

variable {A} {B : CRing}

def ev (p : OMA.S_mo_461939.RingHom A B) (d : D B) :
    OMA.S_mo_461939.RingHom (dual A) B where
  toFun x := B.add (p.toFun x.1) (B.mul (p.toFun x.2) d.val)
  map_zero := by simp only [dual, p.map_zero, zm, B.zero_add]
  map_one := by simp only [dual, p.map_zero, p.map_one, zm, az]
  map_add := by
    intros
    simp only [dual, p.map_add, rd, B.add_assoc, swap B]
  map_mul := by
    intro x y
    simp only [dual, p.map_add, p.map_mul, rd, B.left_distrib, B.mul_assoc]
    have h (z : B.carrier) : B.mul d.val (B.mul z d.val) = B.zero := by
      rw [← B.mul_assoc, B.mul_comm d.val, B.mul_assoc, d.property, mz]
    rw [h, mz, az, B.mul_comm d.val, B.add_assoc, B.add_comm (B.mul (p.toFun x.2) _)]

lemma represent (f : InternalDFun A) (p : OMA.S_mo_461939.RingHom A B) (d : D B) :
    f.app B p d = (ev p d).toFun (f.app (dual A) (inc A) (eps A)) := by
  have hc : (ev p d).comp (inc A) = p := by
    have e : ((ev p d).comp (inc A)).toFun = p.toFun := by
      funext x
      simp only [RingHom.comp, ev, inc, p.map_zero, zm, az]
    generalize (ev p d).comp (inc A) = q at e ⊢
    cases q
    cases p
    cases e
    rfl
  have hd : mapD (ev p d) (eps A) = d := by
    apply Subtype.ext
    simp only [mapD, ev, eps, p.map_zero, p.map_one, B.one_mul, B.zero_add]
  rw [f.natural, hc, hd]

lemma internal (f : InternalDFun A) :
    ∃ b : A.carrier,
      (∀ (C : CRing) (p : OMA.S_mo_461939.RingHom A C) (d : D C),
        f.app C p d = C.add (p.toFun (f.app A (RingHom.id A) (zeroD A))) (C.mul (p.toFun b) d.val)) ∧
      (∀ b' : A.carrier,
        (∀ (C : CRing) (p : OMA.S_mo_461939.RingHom A C) (d : D C),
          f.app C p d = C.add (p.toFun (f.app A (RingHom.id A) (zeroD A))) (C.mul (p.toFun b') d.val)) →
        b' = b) := by
  let t : A.carrier × A.carrier := f.app (dual A) (inc A) (eps A)
  refine ⟨t.2, ?_, ?_⟩
  · intro C p d
    have h := represent f (RingHom.id A) (zeroD A)
    change _ = A.add t.1 (A.mul t.2 A.zero) at h
    rw [mz, az] at h
    rw [h, represent f p d]
    rfl
  · intro b h
    have e := congrArg (Prod.snd (α := A.carrier) (β := A.carrier)) (h (dual A) (inc A) (eps A))
    simp only [dual, inc, eps, zm, A.zero_add, az, A.mul_comm b A.one, A.one_mul] at e
    exact e.symm

lemma collapse (k : KockLawvere A) (x y : A.carrier) : x = y := by
  classical
  let f : D A → A.carrier := fun d => if d.val = A.zero then A.zero else A.one
  have hf : f (zeroD A) = A.zero := if_pos rfl
  obtain ⟨b, hb, _⟩ := k f
  have hd (d : D A) : d.val = A.zero := by
    by_contra hn
    have e := hb d
    rw [hf, A.zero_add, show f d = A.one from if_neg hn] at e
    apply hn
    calc
      d.val = A.mul A.one d.val := (A.one_mul _).symm
      _ = A.zero := by rw [e, A.mul_assoc, d.property, mz]
  obtain ⟨c, _, hc⟩ := k (fun _ => A.zero)
  have he (z : A.carrier) : z = c := by
    apply hc
    intro d
    rw [hd, mz, A.zero_add]
  exact (he x).trans (he y).symm

def integers : CRing where
  carrier := Int
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

def shift (f : InternalRFun A) (x : A.carrier) : InternalDFun A where
  app C p d := f.app C p (C.add (p.toFun x) d.val)
  natural := by
    intro C E q p d
    rw [f.natural, q.map_add]
    rfl

lemma base (f : InternalRFun A) (x : A.carrier) (p : OMA.S_mo_461939.RingHom A B) :
    p.toFun ((shift f x).app A (RingHom.id A) (zeroD A)) = f.app B p (p.toFun x) := by
  change p.toFun (f.app A (RingHom.id A) (A.add x A.zero)) = _
  rw [az, f.natural]
  rfl

end Infinitesimal

open Infinitesimal OMA.S_mo_461939

theorem OMA.solution : type_of% @OMA.S_mo_461939.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨integers, ?_⟩, fun _ f => internal f, ?_⟩
  · intro R k
    exact ⟨fun a b _ => collapse k a b, fun h => (h (collapse k _ _)).elim⟩
  · intro R k h
    exact (h (collapse k _ _)).elim
  · intro R k h
    exact (h (collapse k _ _)).elim
  · intro R k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f x
      exact ⟨R.zero, fun _ => collapse k _ _, fun _ _ => collapse k _ _⟩
    · intros
      exact fun _ => collapse k _ _
    · intros
      exact fun _ => collapse k _ _
    · intros
      exact fun _ => collapse k _ _
  · exact Int.zero_ne_one
  · intro A f x
    obtain ⟨y, h, u⟩ := internal (shift f x)
    refine ⟨y, ?_, ?_⟩
    · intro B p d
      rw [← base f x p]
      exact h B p d
    · intro z hz
      apply u
      intro B p d
      rw [base]
      exact hz B p d
