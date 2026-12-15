import OMAStatements.S_mo_420727
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Prod

namespace BVProof

open OMA.S_mo_420727

variable (A : BVAlgebra)

private instance : Add A.Carrier := ⟨A.add⟩
private instance : Zero A.Carrier := ⟨A.zero⟩
private instance : Neg A.Carrier := ⟨A.neg⟩

private instance group : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := (A.add_comm a A.zero).trans (A.zero_add a)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := (A.add_comm (A.neg a) a).trans (A.add_neg a)
  add_comm := A.add_comm

private lemma addE (x y : A.Carrier) : A.add x y = x + y := rfl
private lemma negE (x : A.Carrier) : A.neg x = -x := rfl
private lemma zeroE : A.zero = 0 := rfl

private lemma mapZero (f : A.Carrier → A.Carrier)
    (h : ∀ x y, f (A.add x y) = A.add (f x) (f y)) : f A.zero = A.zero := by
  apply add_left_cancel (a := f A.zero)
  change A.add _ _ = A.add _ _
  rw [← h, A.zero_add, A.add_comm, A.zero_add]

private lemma mapNeg (f : A.Carrier → A.Carrier)
    (h : ∀ x y, f (A.add x y) = A.add (f x) (f y)) (x : A.Carrier) :
    f (A.neg x) = A.neg (f x) := by
  apply eq_neg_of_add_eq_zero_right
  exact (h x (A.neg x)).symm.trans (by rw [A.add_neg, mapZero A f h]; rfl)

private lemma mulNeg (x y : A.Carrier) :
    A.mul x (A.neg y) = A.neg (A.mul x y) :=
  mapNeg A (A.mul x) (A.left_distrib x) y

private lemma negMul (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) :=
  mapNeg A (fun z => A.mul z y) (fun u v => A.right_distrib u v y) x

private lemma deltaNeg (x : A.Carrier) :
    A.delta (A.neg x) = A.neg (A.delta x) :=
  mapNeg A A.delta A.delta_add x

private lemma homSign {p : Bool} {a : A.Carrier} (s : Bool)
    (ha : A.isHom p a) : A.isHom p (signAct A.neg s a) := by
  cases s
  · exact ha
  · exact A.hom_neg ha

private lemma hom {p q : Bool} {a b : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) :
    A.isHom (xor (!p) q) (bvBracket A p a b) := by
  have h₁ := A.hom_delta (A.hom_mul ha hb)
  have h₂ := A.hom_mul ha (A.hom_delta hb)
  cases p <;> cases q <;>
    exact homSign A _ (A.hom_add h₁ (A.hom_neg (A.hom_add
      (A.hom_mul (A.hom_delta ha) hb) (homSign A _ h₂))))

private lemma skew {p q : Bool} {a b : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) :
    bvBracket A q b a = A.neg (signAct A.neg (!p && !q) (bvBracket A p a b)) := by
  unfold bvBracket
  rw [A.mul_comm_graded ha hb, A.mul_comm_graded ha (A.hom_delta hb),
    A.mul_comm_graded (A.hom_delta ha) hb]
  cases p <;> cases q <;>
    simp [signAct, deltaNeg] <;> simp only [addE, negE] <;> abel

private lemma deriv {p q : Bool} {a b : A.Carrier}
    (_ha : A.isHom p a) (_hb : A.isHom q b) :
    A.delta (bvBracket A p a b) =
      A.add (bvBracket A (!p) (A.delta a) b)
        (signAct A.neg (!p) (bvBracket A p a (A.delta b))) := by
  have mz (x : A.Carrier) : A.mul x A.zero = A.zero :=
    mapZero A (A.mul x) (A.left_distrib x)
  have zm (x : A.Carrier) : A.mul A.zero x = A.zero :=
    mapZero A (fun z => A.mul z x) (fun u v => A.right_distrib u v x)
  cases p <;>
    simp [bvBracket, signAct, A.delta_add, deltaNeg, A.delta_sq, mz, zm] <;>
    simp only [addE, negE, zeroE] <;> abel

private lemma isolate {x y z : A.Carrier} (h : A.add x y = z) :
    x = A.add z (A.neg y) := by
  rw [← h, A.add_assoc, A.add_neg, A.add_comm, A.zero_add]

private lemma leib {p q r : Bool} {a b c : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) (hc : A.isHom r c) :
    bvBracket A p a (A.mul b c) =
      A.add (A.mul (bvBracket A p a b) c)
        (signAct A.neg (!p && q) (A.mul b (bvBracket A p a c))) := by
  have h := isolate A (A.delta_second_order ha hb hc)
  unfold bvBracket
  rw [← A.mul_assoc a b c, h]
  have ba := A.mul_comm_graded ha hb
  have bda := A.mul_comm_graded (A.hom_delta ha) hb
  cases p <;> cases q <;>
    simp [signAct, A.left_distrib, A.right_distrib, mulNeg, negMul,
      ← A.mul_assoc, ba, bda] <;>
    simp only [addE, negE] <;> abel

private lemma bracketAdd (p : Bool) (a x y : A.Carrier) :
    bvBracket A p a (A.add x y) = A.add (bvBracket A p a x) (bvBracket A p a y) := by
  cases p <;>
    simp [bvBracket, signAct, A.left_distrib, A.delta_add] <;>
    simp only [addE, negE] <;> abel

private lemma bracketSign (p s : Bool) (a x : A.Carrier) :
    bvBracket A p a (signAct A.neg s x) = signAct A.neg s (bvBracket A p a x) := by
  cases s
  · rfl
  · exact mapNeg A (bvBracket A p a) (bracketAdd A p a) x

private lemma bracketDelta {p q : Bool} {a x : A.Carrier}
    (ha : A.isHom p a) (hx : A.isHom q x) :
    bvBracket A p a (A.delta x) =
      signAct A.neg (!p)
        (A.add (A.delta (bvBracket A p a x)) (A.neg (bvBracket A (!p) (A.delta a) x))) := by
  rw [deriv A ha hx]
  cases p <;> simp [signAct, addE, negE]

private lemma bracketEq (p : Bool) (a b : A.Carrier) :
    bvBracket A p a b = signAct A.neg p
      (A.add (A.delta (A.mul a b))
        (A.neg (A.add (A.mul (A.delta a) b) (signAct A.neg p (A.mul a (A.delta b)))))) :=
  rfl

private lemma jacobi {p q r : Bool} {a b c : A.Carrier}
    (ha : A.isHom p a) (hb : A.isHom q b) (hc : A.isHom r c) :
    bvBracket A p a (bvBracket A q b c) =
      A.add (bvBracket A (xor (!p) q) (bvBracket A p a b) c)
        (signAct A.neg (!p && !q) (bvBracket A q b (bvBracket A p a c))) := by
  have bn := mapNeg A (bvBracket A p a) (bracketAdd A p a)
  rw [bracketEq A q b c, bracketSign, bracketAdd, bn, bracketAdd, bracketSign]
  rw [bracketDelta A ha (A.hom_mul hb hc), leib A ha hb hc,
    leib A (A.hom_delta ha) hb hc, leib A ha (A.hom_delta hb) hc,
    leib A ha hb (A.hom_delta hc), bracketDelta A ha hc]
  rw [bracketEq A (xor (!p) q) (bvBracket A p a b) c,
    bracketEq A q b (bvBracket A p a c), deriv A ha hb]
  cases p <;> cases q <;>
    simp [signAct, A.delta_add, deltaNeg, A.left_distrib, A.right_distrib,
      mulNeg, negMul] <;>
    simp only [addE, negE] <;> abel

private def plus (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

private def times (a b : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (a.1 && b.1, xor (a.1 && b.2.1) (a.2.1 && b.1),
    xor (a.1 && b.2.2) (a.2.2 && b.1))

private def d (a : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (a.2.1, false, false)

private lemma trivialSign (s : Bool) (x : Bool × Bool × Bool) : signAct id s x = x := by
  cases s <;> rfl

set_option maxHeartbeats 2000000 in
private def exampleBV : BVAlgebra where
  Carrier := Bool × Bool × Bool
  zero := (false, false, false)
  one := (true, false, false)
  add := plus
  neg := id
  mul := times
  delta := d
  isHom := fun _ _ => True
  add_comm := by decide +kernel
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_neg := by decide +kernel
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  hom_zero := fun _ => trivial
  hom_one := trivial
  hom_add := fun _ _ => trivial
  hom_neg := fun _ => trivial
  hom_mul := fun _ _ => trivial
  hom_delta := fun _ => trivial
  mul_comm_graded := by
    intro p q a b _ _
    rw [trivialSign]
    revert a b
    decide +kernel
  delta_add := by intros; rfl
  delta_one := rfl
  delta_sq := by intros; rfl
  delta_second_order := by
    intro p q r a b c _ _ _
    simp only [trivialSign]
    revert a b c
    decide +kernel

private lemma witness :
    ∃ (A : BVAlgebra) (p q : Bool) (a b : A.Carrier),
      A.isHom p a ∧ A.isHom q b ∧ bvBracket A p a b ≠ A.zero := by
  refine ⟨exampleBV, true, false, (false, true, false), (false, false, true),
    trivial, trivial, ?_⟩
  exact fun h => Bool.noConfusion (congrArg (fun x : Bool × Bool × Bool => x.2.2) h)

end BVProof

theorem OMA.solution : type_of% @OMA.S_mo_420727.main :=
  ⟨BVProof.hom, BVProof.skew, BVProof.leib, BVProof.deriv, BVProof.jacobi, BVProof.witness⟩
