import OMAStatements.S_mo_419959
import Mathlib.Tactic.Ring

open OMA.S_mo_419959

namespace TwistProof

variable {G C : Type} (M : MCGWithTwists G C)

lemma revPos {g : G} (h : InPosMonoid M g) : InNegMonoid M (M.revConj g) := by
  induction h with
  | one => rw [M.revConj_one]; exact .one
  | twist_mul c _ ih =>
    rw [M.revConj_mul, M.revConj_twist]
    exact .negTwist_mul _ ih

lemma revNeg {g : G} (h : InNegMonoid M g) : InPosMonoid M (M.revConj g) := by
  induction h with
  | one => rw [M.revConj_one]; exact .one
  | negTwist_mul c _ ih =>
    have e := M.revConj_twist (M.revCurve c)
    rw [M.revCurve_invol] at e
    rw [M.revConj_mul, ← e, M.revConj_invol]
    exact .twist_mul _ ih

lemma leftInv (x : G) : M.mul (M.inv x) x = M.one := by
  calc
    _ = M.mul (M.mul (M.inv x) x) (M.mul (M.inv x) (M.inv (M.inv x))) := by
      rw [M.mul_inv_cancel, M.mul_one]
    _ = M.one := by
      rw [M.mul_assoc, ← M.mul_assoc x, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

lemma uniqueInv {x y : G} (h : M.mul x y = M.one) : M.inv x = y := by
  calc
    _ = M.mul (M.inv x) (M.mul x y) := by rw [h, M.mul_one]
    _ = y := by rw [← M.mul_assoc, leftInv, M.one_mul]

lemma invProd (x y : G) : M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  apply uniqueInv
  rw [M.mul_assoc, ← M.mul_assoc y, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]

lemma posMul {x y : G} (hx : InPosMonoid M x) (hy : InPosMonoid M y) :
    InPosMonoid M (M.mul x y) := by
  induction hx with
  | one => rwa [M.one_mul]
  | twist_mul c _ ih => rw [M.mul_assoc]; exact .twist_mul c ih

lemma negMul {x y : G} (hx : InNegMonoid M x) (hy : InNegMonoid M y) :
    InNegMonoid M (M.mul x y) := by
  induction hx with
  | one => rwa [M.one_mul]
  | negTwist_mul c _ ih => rw [M.mul_assoc]; exact .negTwist_mul c ih

lemma invIff (g : G) : InPosMonoid M g ↔ InNegMonoid M (M.inv g) := by
  have e : M.inv M.one = M.one := uniqueInv M (M.one_mul _)
  have d : ∀ x, M.inv (M.inv x) = x := fun x => uniqueInv M (leftInv M x)
  constructor
  · intro h
    induction h with
    | one => rw [e]; exact .one
    | twist_mul c _ ih =>
      rw [invProd]
      apply negMul M ih
      rw [← M.mul_one (M.inv (M.twist c))]
      exact .negTwist_mul c .one
  · have aux : ∀ x, InNegMonoid M x → InPosMonoid M (M.inv x) := by
      intro x hx
      induction hx with
      | one => rw [e]; exact .one
      | negTwist_mul c _ ih =>
        rw [invProd, d]
        apply posMul M ih
        rw [← M.mul_one (M.twist c)]
        exact .twist_mul c .one
    intro h
    simpa only [d] using aux _ h

lemma entries {X Y : SL2Z} (a : X.val.a11 = Y.val.a11) (b : X.val.a12 = Y.val.a12)
    (c : X.val.a21 = Y.val.a21) (d : X.val.a22 = Y.val.a22) : X = Y := by
  apply Subtype.ext
  cases X with
  | mk x hx =>
    cases Y with
    | mk y hy =>
      cases x
      cases y
      simp_all

def prod (X Y : SL2Z) : SL2Z :=
  ⟨mat2Mul X.val Y.val, by
    calc
      _ = mat2Det X.val * mat2Det Y.val := by simp only [mat2Det, mat2Mul]; ring
      _ = 1 := by rw [X.property, Y.property, Int.mul_one]⟩

def adj (X : SL2Z) : SL2Z :=
  ⟨⟨X.val.a22, -X.val.a12, -X.val.a21, X.val.a11⟩, by
    convert X.property using 1
    simp only [mat2Det]
    ring⟩

def refl (X : SL2Z) : SL2Z :=
  ⟨⟨X.val.a11, -X.val.a12, -X.val.a21, X.val.a22⟩, by
    convert X.property using 1
    simp only [mat2Det]
    ring⟩

def torus : MCGWithTwists SL2Z Bool where
  mul := prod
  one := ⟨⟨1, 0, 0, 1⟩, rfl⟩
  inv := adj
  mul_assoc X Y Z := by
    apply entries <;> simp only [prod, mat2Mul] <;> ring
  one_mul X := by apply entries <;> simp [prod, mat2Mul]
  mul_one X := by apply entries <;> simp [prod, mat2Mul]
  mul_inv_cancel X := by
    have h := X.property
    unfold mat2Det at h
    apply entries <;> simp only [prod, adj, mat2Mul]
    · refine Eq.trans ?_ h; ring
    · ring
    · ring
    · refine Eq.trans ?_ h; ring
  twist b := if b then sl2TwistA else sl2TwistB
  revCurve := id
  revConj := refl
  revConj_one := by rfl
  revConj_mul X Y := by apply entries <;> simp only [prod, refl, mat2Mul] <;> ring
  revConj_invol X := by apply entries <;> simp [refl]
  revConj_twist b := by cases b <;> rfl
  revCurve_invol _ := rfl

lemma detApply (P : Mat3Z) (u v w : Vec3Z) :
    det3 (apply3 P u) (apply3 P v) (apply3 P w) = mat3Det P * det3 u v w := by
  simp only [mat3Det, det3, apply3]
  ring

end TwistProof

open TwistProof

theorem OMA.solution : type_of% @OMA.S_mo_419959.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G C M
    refine ⟨?_, invIff M⟩
    exact ⟨fun x => ⟨M.revConj x.val, revPos M x.property⟩,
      fun y => ⟨M.revConj y.val, revNeg M y.property⟩,
      fun x => Subtype.ext (M.revConj_invol x.val),
      fun y => Subtype.ext (M.revConj_invol y.val),
      M.revConj_one, fun x y _ => M.revConj_mul x.val y.val⟩
  · refine ⟨torus, rfl, rfl, rfl, rfl, ?_⟩
    intro X
    change (refl X).val = _
    simp [TwistProof.refl, mat2Mul, mat2Refl]
  · intro c P hc hp u v w
    constructor
    · unfold contactFormEval
      rw [detApply, hp]
      ring
    · omega
