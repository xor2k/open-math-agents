import OMAStatements.S_mo_104127
import Mathlib

open OMA.S_mo_104127

namespace Coh
variable {X Y C : Type} {H : GrpStruct X} {Q : GrpStruct Y} {A : AbGrpStruct C}

abbrev additive (A : AbGrpStruct C) : AddCommGroup C :=
  letI : Zero C := ⟨A.one⟩
  letI : Add C := ⟨A.mul⟩
  letI : Neg C := ⟨A.inv⟩
  { add := A.mul
    zero := A.one
    neg := A.inv
    add_assoc := A.mul_assoc
    zero_add := A.one_mul
    add_zero a := (A.mul_comm _ _).trans (A.one_mul a)
    add_comm := A.mul_comm
    neg_add_cancel := A.inv_mul_cancel
    nsmul := nsmulRec
    zsmul := zsmulRec }

lemma plus (A : AbGrpStruct C) : letI := additive A
    ∀ a b, A.mul a b = a + b := fun _ _ => rfl
lemma minus (A : AbGrpStruct C) : letI := additive A
    ∀ a, A.inv a = -a := fun _ => rfl
lemma unitEq (A : AbGrpStruct C) : letI := additive A
    A.one = 0 := rfl

lemma extF {u v : NormCocycle3 Q A} (h : ∀ x y z, u.f x y z = v.f x y z) : u = v := by
  cases u
  cases v
  congr
  exact funext fun x => funext fun y => funext (h x y)

def prod (u v : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.mul (u.f x y z) (v.f x y z)
  norm1 := by simp [u.norm1, v.norm1, A.one_mul]
  norm2 := by simp [u.norm2, v.norm2, A.one_mul]
  norm3 := by simp [u.norm3, v.norm3, A.one_mul]
  cocycle x y z w := by
    let inst := additive A
    have h := u.cocycle x y z w
    have k := v.cocycle x y z w
    simp only [plus A] at h k ⊢
    linear_combination (norm := abel) h + k

def rev (u : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.inv (u.f x y z)
  norm1 := by let inst := additive A; simp [u.norm1, minus A, unitEq A]
  norm2 := by let inst := additive A; simp [u.norm2, minus A, unitEq A]
  norm3 := by let inst := additive A; simp [u.norm3, minus A, unitEq A]
  cocycle x y z w := by
    let inst := additive A
    have h := u.cocycle x y z w
    simp only [plus A, minus A] at h ⊢
    linear_combination (norm := abel) -h

def trivialC (Q : GrpStruct Y) (A : AbGrpStruct C) : NormCocycle3 Q A where
  f _ _ _ := A.one
  norm1 _ _ := rfl
  norm2 _ _ := rfl
  norm3 _ _ := rfl
  cocycle := by simp [A.one_mul]

lemma prodRel (a b c : NormCocycle3 Q A) (h : H3Rel Q A b c) :
    H3Rel Q A (prod a b) (prod a c) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x y z => ?_⟩
  let inst := additive A
  rw [← he]
  simp only [prod, plus A, minus A]
  abel

lemma prodComm (a b : NormCocycle3 Q A) : prod a b = prod b a :=
  extF fun _ _ _ => A.mul_comm _ _

lemma revRel (b c : NormCocycle3 Q A) (h : H3Rel Q A b c) :
    H3Rel Q A (rev b) (rev c) := by
  obtain ⟨e, he⟩ := h
  let inst := additive A
  refine ⟨⟨fun x y => A.inv (e.g x y), ?_, ?_⟩, ?_⟩
  · simp [e.norm1, minus A, unitEq A]
  · simp [e.norm2, minus A, unitEq A]
  · intro x y z
    specialize he x y z
    simp only [rev, coboundary3, plus A, minus A] at he ⊢
    linear_combination (norm := abel) -he

def cohom (Q : GrpStruct Y) (A : AbGrpStruct C) : AbGrpStruct (H3 Q A) where
  mul := Quot.map₂ prod prodRel (by
    intro a b c h
    rw [prodComm, prodComm _ c]
    exact prodRel _ _ _ h)
  one := Quot.mk _ (trivialC Q A)
  inv := Quot.map rev revRel
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk (H3Rel Q A))
      (show prod (prod a b) c = prod a (prod b c) from extF fun _ _ _ => A.mul_assoc _ _ _)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk (H3Rel Q A))
      (show prod (trivialC Q A) a = a from extF fun _ _ _ => A.one_mul _)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk (H3Rel Q A)) (prodComm a b)
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk (H3Rel Q A))
      (show prod (rev a) a = trivialC Q A from extF fun _ _ _ => A.inv_mul_cancel _)

lemma mapOne (p : GrpHom H Q) : p.toFun H.one = Q.one := by
  have h := p.map_mul H.one H.one
  rw [H.one_mul] at h
  have k := congrArg (Q.mul (Q.inv (p.toFun H.one))) h
  rw [← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul] at k
  exact k.symm

def pre (p : GrpHom H Q) (u : NormCocycle3 Q A) : NormCocycle3 H A where
  f x y z := u.f (p.toFun x) (p.toFun y) (p.toFun z)
  norm1 := by simp [mapOne, u.norm1]
  norm2 := by simp [mapOne, u.norm2]
  norm3 := by simp [mapOne, u.norm3]
  cocycle := by intros; simp only [p.map_mul]; apply u.cocycle

def pull (A : AbGrpStruct C) (p : GrpHom H Q) : AbHom (cohom Q A) (cohom H A) where
  toFun := Quot.map (pre p) (by
    rintro a b ⟨e, he⟩
    refine ⟨⟨fun x y => e.g (p.toFun x) (p.toFun y), ?_, ?_⟩, ?_⟩
    · simp [mapOne, e.norm1]
    · simp [mapOne, e.norm2]
    · intro x y z
      simpa only [pre, coboundary3, p.map_mul] using he (p.toFun x) (p.toFun y) (p.toFun z))
  map_mul := by rintro ⟨a⟩ ⟨b⟩; rfl

lemma conjugate (p q : GrpHom H Q) (g : Y)
    (h : ∀ x, q.toFun x = Q.mul (Q.mul g (p.toFun x)) (Q.inv g))
    (u : NormCocycle3 Q A) : H3Rel H A (pre p u) (pre q u) := by
  have move (x) : Q.mul (q.toFun x) g = Q.mul g (p.toFun x) := by
    rw [h, Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]
  let inst := additive A
  refine ⟨⟨fun x y => u.f g (p.toFun x) (p.toFun y) +
    -u.f (q.toFun x) g (p.toFun y) + u.f (q.toFun x) (q.toFun y) g, ?_, ?_⟩, ?_⟩
  · simp [mapOne, u.norm1, u.norm2, unitEq A]
  · simp [mapOne, u.norm2, u.norm3, unitEq A]
  · intro x y z
    have a := u.cocycle g (p.toFun x) (p.toFun y) (p.toFun z)
    have b := u.cocycle (q.toFun x) g (p.toFun y) (p.toFun z)
    have c := u.cocycle (q.toFun x) (q.toFun y) g (p.toFun z)
    have d := u.cocycle (q.toFun x) (q.toFun y) (q.toFun z) g
    simp only [pre, coboundary3, p.map_mul, q.map_mul, move, plus A, minus A] at a b c d ⊢
    linear_combination (norm := abel) a - b + c - d

def tors (A : AbGrpStruct C) : AbGrpStruct (TwoTorsion A) where
  mul x y := ⟨A.mul x.val y.val, by
    let inst := additive A
    have a := x.property
    have b := y.property
    simp only [plus A, unitEq A] at a b ⊢
    linear_combination (norm := abel) a + b⟩
  one := ⟨A.one, A.one_mul _⟩
  inv x := x
  mul_assoc _ _ _ := Subtype.ext (A.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (A.one_mul _)
  mul_comm _ _ := Subtype.ext (A.mul_comm _ _)
  inv_mul_cancel x := Subtype.ext x.property

def value (u : NormCocycle3 z2Grp A) : TwoTorsion A :=
  ⟨u.f true true true, by
    have h := u.cocycle true true true true
    rw [show z2Grp.mul true true = z2Grp.one from rfl, u.norm1, u.norm2, u.norm3,
      A.one_mul, A.mul_comm _ A.one, A.one_mul] at h
    exact h⟩

lemma valueRel (u v : NormCocycle3 z2Grp A) (h : H3Rel z2Grp A u v) :
    value u = value v := by
  obtain ⟨e, he⟩ := h
  apply Subtype.ext
  change u.f true true true = v.f true true true
  let inst := additive A
  specialize he true true true
  simp only [coboundary3, show z2Grp.mul true true = z2Grp.one from rfl,
    e.norm1, e.norm2, plus A, minus A, unitEq A] at he
  linear_combination (norm := abel) he

def evaluate (A : AbGrpStruct C) : AbHom (cohom z2Grp A) (tors A) where
  toFun := Quot.lift value valueRel
  map_mul := by rintro ⟨a⟩ ⟨b⟩; rfl

def represent (a : TwoTorsion A) : NormCocycle3 z2Grp A where
  f x y z := if x && y && z then a.val else A.one
  norm1 := by simp [z2Grp]
  norm2 := by simp [z2Grp]
  norm3 := by simp [z2Grp]
  cocycle x y z w := by
    have right (b) : A.mul b A.one = b := (A.mul_comm _ _).trans (A.one_mul _)
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp [z2Grp, A.one_mul, right, a.property]

lemma valueInj (u v : NormCocycle3 z2Grp A) (h : value u = value v) : u = v := by
  apply extF
  intro x y z
  cases x
  · exact (u.norm1 _ _).trans (v.norm1 _ _).symm
  cases y
  · exact (u.norm2 _ _).trans (v.norm2 _ _).symm
  cases z
  · exact (u.norm3 _ _).trans (v.norm3 _ _).symm
  exact congrArg Subtype.val h

def includeT (A : AbGrpStruct C) : AbHom (tors A) (cohom z2Grp A) where
  toFun a := Quot.mk _ (represent a)
  map_mul a b := congrArg (Quot.mk (H3Rel z2Grp A))
    (valueInj (represent ((tors A).mul a b)) (prod (represent a) (represent b)) rfl)

lemma recover (c : H3 z2Grp A) : (includeT A).toFun ((evaluate A).toFun c) = c := by
  obtain ⟨u⟩ := c
  exact congrArg (Quot.mk (H3Rel z2Grp A)) (valueInj (represent (value u)) u rfl)

end Coh

open Coh

theorem OMA.solution : type_of% @OMA.S_mo_104127.main := by
  constructor
  · intro X Y C H Q A
    refine ⟨cohom Q A, cohom H A, pull A, ?_, ?_, ?_, ?_⟩
    · exact fun a b => ⟨prod a b, fun _ _ _ => rfl, rfl⟩
    · exact fun a b => ⟨prod a b, fun _ _ _ => rfl, rfl⟩
    · exact fun p u => ⟨pre p u, fun _ _ _ => rfl, rfl⟩
    · rintro p q g h ⟨u⟩
      exact Quot.sound (conjugate p q g h u)
  · intro C A
    refine ⟨cohom z2Grp A, tors A, evaluate A, includeT A, fun _ _ => rfl, rfl,
      fun _ => rfl, fun c => recover c, fun _ => rfl, ?_⟩
    intro ζ ne sq allT
    let a : TwoTorsion A := ⟨ζ, sq⟩
    refine ⟨(includeT A).toFun (tors A).one, (includeT A).toFun a, ?_, ?_⟩
    · intro h
      exact ne (congrArg (fun c => ((evaluate A).toFun c).val) h).symm
    · intro c
      have aux (b : TwoTorsion A) (hb : ((evaluate A).toFun c).val = b.val) :
          c = (includeT A).toFun b :=
        (recover c).symm.trans (congrArg (includeT A).toFun (Subtype.ext hb))
      exact (allT _ ((evaluate A).toFun c).property).imp (aux (tors A).one) (aux a)
