import OMAStatements.S_mo_44237
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Prod

open OMA.S_mo_44237

namespace OMA.Mo44237Proof

private theorem fixed_zero {K : FieldData} (V : VecSpace K) (a : K.carrier) :
    V.smul a V.zero = V.zero := by
  let w := V.smul a V.zero
  have h : V.add w w = w := by
    change V.add (V.smul a V.zero) (V.smul a V.zero) = V.smul a V.zero
    rw [← V.smul_add, V.zero_add]
  have hc := congrArg (V.add (V.neg w)) h
  rwa [← V.add_assoc, V.add_left_neg, V.zero_add] at hc

private theorem zero_scalar {K : FieldData} (V : VecSpace K) (v : V.carrier) :
    V.smul K.zero v = V.zero := by
  let w := V.smul K.zero v
  have h : V.add w w = w := by
    change V.add (V.smul K.zero v) (V.smul K.zero v) = V.smul K.zero v
    rw [← V.add_smul, K.zero_add]
  have hc := congrArg (V.add (V.neg w)) h
  rwa [← V.add_assoc, V.add_left_neg, V.zero_add] at hc

private theorem cancel_scalar {K : FieldData} (V : VecSpace K) {v : V.carrier}
    (hv : v ≠ V.zero) {a b : K.carrier} (h : V.smul a v = V.smul b v) :
    a = b := by
  have hz : V.smul (K.add (K.neg a) b) v = V.zero := by
    rw [V.add_smul, ← h, ← V.add_smul, K.add_left_neg, zero_scalar]
  have hc : K.add (K.neg a) b = K.zero := by
    by_contra hn
    apply hv
    let d := K.add (K.neg a) b
    have hh := congrArg (V.smul (K.inv d)) hz
    change V.smul (K.inv d) (V.smul d v) = V.smul (K.inv d) V.zero at hh
    rwa [← V.mul_smul, K.mul_comm (K.inv d) d, K.mul_inv_cancel d hn,
      V.one_smul, fixed_zero] at hh
  have hh := congrArg (K.add a) hc
  rw [← K.add_assoc, K.add_comm a (K.neg a), K.add_left_neg, K.zero_add,
    K.add_comm a K.zero, K.zero_add] at hh
  exact hh.symm

private def toImage {K : FieldData} {E F : VecSpace K} (f : LinMap E F) :
    Coimage f → ImSub f :=
  Quot.lift (fun x => ⟨f.fn x, x, rfl⟩) (fun _ _ h => Subtype.ext h)

private noncomputable def ofImage {K : FieldData} {E F : VecSpace K} (f : LinMap E F)
    (y : ImSub f) : Coimage f :=
  Quot.mk (KerRel f) (Classical.choose y.property)

private theorem from_to {K : FieldData} {E F : VecSpace K} (f : LinMap E F)
    (x : Coimage f) : ofImage f (toImage f x) = x := by
  induction x using Quot.inductionOn with
  | _ x =>
    apply Quot.sound
    exact Classical.choose_spec (toImage f (Quot.mk (KerRel f) x)).property

private theorem to_from {K : FieldData} {E F : VecSpace K} (f : LinMap E F)
    (y : ImSub f) : toImage f (ofImage f y) = y :=
  Subtype.ext (Classical.choose_spec y.property)

private theorem determinant (B : BundleDetModel) (E F : B.Bundle) (D : B.Pic.carrier)
    (h : B.det F = B.Pic.add (B.det E) D) (hD : D ≠ B.Pic.zero) : ¬ B.Iso E F := by
  intro hi
  rw [← B.det_of_iso E F hi] at h
  have hc := congrArg (B.Pic.add (B.Pic.neg (B.det E))) h
  rw [← B.Pic.add_assoc, B.Pic.add_left_neg, B.Pic.zero_add] at hc
  exact hD hc.symm

private abbrev field3 : FieldData where
  carrier := ZMod 3
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

private abbrev plane : VecSpace field3 where
  carrier := ZMod 3 × ZMod 3
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul _

private def firstMap : LinMap plane plane where
  fn x := (x.1, 0)
  map_zero := rfl
  map_add x y := by
    change (x.1 + y.1, (0 : ZMod 3)) = (x.1 + y.1, 0 + 0)
    rw [add_zero]
  map_smul a x := by
    change (a * x.1, (0 : ZMod 3)) = (a * x.1, a * (0 : ZMod 3))
    rw [mul_zero]

private def toCoker (k : KerSub firstMap) : CokerQuot firstMap :=
  Quot.mk (CokerRel firstMap) (0, k.1.2)

private def fromCoker : CokerQuot firstMap → KerSub firstMap :=
  Quot.lift (fun y => ⟨(0, y.2), rfl⟩) (by
    rintro y z ⟨x, hx⟩
    have hs := congrArg (fun w : plane.carrier => w.2) hx
    change y.2 + -z.2 = 0 at hs
    have he : y.2 = z.2 := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hs)
    exact Subtype.ext (congrArg (fun t : ZMod 3 => ((0 : ZMod 3), t)) he))

private def complete : CompleteMap2 plane plane where
  f1 := firstMap
  f2 := toCoker
  f2_inv := fromCoker
  f2_left_inv k := by
    have h := congrArg (fun w : plane.carrier => w.1) k.property
    change k.1.1 = 0 at h
    apply Subtype.ext
    exact Prod.ext h.symm rfl
  f2_right_inv q := by
    induction q using Quot.inductionOn with
    | _ y =>
      apply Quot.sound
      refine ⟨(-y.1, 0), ?_⟩
      change ((0 : ZMod 3) + -y.1, y.2 + -y.2) = (-y.1, 0)
      rw [zero_add, add_neg_cancel]
  f2_zero := rfl
  f2_smul a k := by
    change Quot.mk (CokerRel firstMap) (0, a * k.1.2) =
      Quot.mk (CokerRel firstMap) (a * (0 : ZMod 3), a * k.1.2)
    rw [mul_zero]

private def model : BundleDetModel where
  Pic := {
    carrier := Int
    zero := 0
    add := (· + ·)
    neg := (- ·)
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_left_neg := neg_add_cancel }
  Bundle := Int
  Iso := Eq
  det := id
  det_of_iso := fun _ _ h => h

end OMA.Mo44237Proof

open OMA.Mo44237Proof

theorem OMA.solution : type_of% @OMA.S_mo_44237.main := by
  refine ⟨?_, ?_, determinant, ?_⟩
  · intro K E F M
    refine ⟨fun p => (toImage M.f1 p.1, M.f2 p.2),
      fun q => (ofImage M.f1 q.1, M.f2_inv q.2), ?_, ?_, ?_, ?_⟩
    · intro p
      exact Prod.ext (from_to M.f1 p.1) (M.f2_left_inv p.2)
    · intro q
      exact Prod.ext (to_from M.f1 q.1) (M.f2_right_inv q.2)
    · intros
      rfl
    · intros
      rfl
  · intro K E F M lam _ hlam
    rintro ⟨x, hx⟩ ⟨k, hk⟩ fwd hf hg ⟨mu, hmu⟩
    let q : Coimage M.f1 := Quot.mk (KerRel M.f1) x
    have h := hmu (q, k)
    have h1 := congrArg (fun p : ImSub M.f1 × CokerQuot M.f1 => p.1.1) h
    change (fwd (q, k)).1.1 = F.smul mu (fwd (q, k)).1.1 at h1
    rw [hf x k] at h1
    have hm : K.one = mu := cancel_scalar F hx ((F.one_smul _).trans h1)
    have h2 := congrArg Prod.snd h
    change smulCoker M.f1 lam (fwd (q, k)).2 =
      smulCoker M.f1 mu (fwd (q, k)).2 at h2
    rw [hg q k] at h2
    have hs (a : K.carrier) :
        M.f2 ⟨E.smul a k.1, by rw [M.f1.map_smul, k.2, fixed_zero]⟩ =
          smulCoker M.f1 a (M.f2 k) := M.f2_smul a k
    rw [← hs lam, ← hs mu] at h2
    have hinj : Function.Injective M.f2 := by
      intro u v huv
      exact (M.f2_left_inv u).symm.trans ((congrArg M.f2_inv huv).trans (M.f2_left_inv v))
    have he : E.smul lam k.1 = E.smul mu k.1 := congrArg Subtype.val (hinj h2)
    exact hlam ((cancel_scalar E hk he).trans hm.symm)
  · refine ⟨field3, plane, plane, complete, (2 : ZMod 3), model,
      (0 : Int), (2 : Int), (2 : Int), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (2 : ZMod 3) ≠ 0
      decide
    · change (2 : ZMod 3) ≠ 1
      decide
    · refine ⟨(1, 0), ?_⟩
      intro h
      have hh := congrArg (fun w : plane.carrier => w.1) h
      change (1 : ZMod 3) = 0 at hh
      exact one_ne_zero hh
    · refine ⟨⟨(0, 1), rfl⟩, ?_⟩
      intro h
      have hh := congrArg (fun w : plane.carrier => w.2) h
      change (1 : ZMod 3) = 0 at hh
      exact one_ne_zero hh
    · rfl
    · change (2 : Int) ≠ 0
      decide
    · apply determinant model (0 : Int) (2 : Int) (2 : Int) rfl
      change (2 : Int) ≠ 0
      decide
