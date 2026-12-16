import OMAStatements.S_mo_402616
import Mathlib.Data.Quot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_402616

namespace MO402616

variable {C D : StableCat} {X Y Z : C.Obj}

def revIso (e : IsoData C.Hom C.id C.comp X Y) : IsoData C.Hom C.id C.comp Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

lemma orth (T : TStructure C) :
    T.coconn Y ↔ ∀ W, T.conn (C.unshift W) → C.HomZero W Y := by
  refine ⟨fun h W hw => T.orth W Y hw h, ?_⟩
  intro h
  let t := T.trunc 1 Y
  have a : T.conn (C.unshift t.geObj) := t.ge_mem
  have b : T.coconn t.leObj := t.le_mem
  have tr := t.tri
  rw [h _ a t.i] at tr
  obtain ⟨s, hs⟩ := C.distTri_split_zero tr
  have c := T.conn_iso (C.shiftUnshift t.geObj) (T.conn_shift _ a)
  have d := T.conn_iso (revIso (C.unshiftShift t.geObj)) c
  rw [T.orth _ _ d b s, C.comp_zero] at hs
  obtain ⟨_, hr⟩ := C.distTri_rotate t.tri
  obtain ⟨i, hi, ih⟩ := C.distTri_zero_iso hr hs.symm
  exact T.coconn_iso ⟨i, t.p, ih, hi⟩ b

lemma move : C.HomZero X (C.shift Y) ↔ C.HomZero (C.unshift X) Y := by
  constructor
  · intro h f
    have e := C.unshiftShift_nat f
    have z := h (C.comp (C.shiftMap f) (C.shiftUnshift X).inv)
    have z' := congrArg (fun u => C.comp u (C.shiftUnshift X).hom) z
    rw [← C.comp_assoc, (C.shiftUnshift X).inv_hom, C.comp_id, C.zero_comp] at z'
    rw [z', C.unshiftMap_zero, C.comp_zero] at e
    rw [← C.comp_id f, ← (C.unshiftShift (C.unshift X)).hom_inv, C.comp_assoc, ← e,
      C.zero_comp]
  · intro h f
    have e := C.shiftUnshift_nat f
    have z := h (C.comp (C.unshiftShift Y).hom (C.unshiftMap f))
    have z' := congrArg (fun u => C.comp (C.unshiftShift Y).inv u) z
    rw [C.comp_assoc, (C.unshiftShift Y).inv_hom, C.id_comp, C.comp_zero] at z'
    rw [z', C.shiftMap_zero, C.comp_zero] at e
    rw [← C.comp_id f, ← (C.shiftUnshift X).hom_inv, C.comp_assoc, ← e, C.zero_comp]

lemma iter (n : Nat) : C.shiftNat n (C.shift X) = C.shiftNat (n+1) X := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg C.shift ih

lemma moveN (n : Nat) :
    C.HomZero X (C.shiftNat n Y) ↔ C.HomZero (C.unshiftNat n X) Y := by
  induction n generalizing Y with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [← iter, ih, move]
    exact Iff.rfl

variable (T : TStructure C)

lemma levels : CoconnInf T X ↔ ∀ n : Nat, T.coconn (C.shiftNat n X) := by
  constructor
  · intro h n
    have a := h (-(Int.ofNat n))
    unfold TStructure.coconnAt at a
    rw [Int.neg_neg] at a
    exact a
  · intro h m
    unfold TStructure.coconnAt
    cases -m with
    | ofNat n => exact h n
    | negSucc n =>
      have u : ∀ j, T.coconn (C.unshiftNat j X) := by
        intro j
        induction j with
        | zero => exact h 0
        | succ j ih => exact T.coconn_unshift _ ih
      exact u (n+1)

lemma test : CoconnInf T Y ↔
    ∀ (n : Nat) W, T.conn (C.unshift W) → C.HomZero (C.unshiftNat n W) Y := by
  simp only [levels, orth, moveN]

lemma shifts (X : C.Obj) (h : CoconnInf T X) :
    CoconnInf T (C.shift X) ∧ CoconnInf T (C.unshift X) := by
  have hx := (levels T).mp h
  have transport (k : Nat) {A B : C.Obj} (e : IsoData C.Hom C.id C.comp A B)
      (ha : T.coconn (C.shiftNat k A)) : T.coconn (C.shiftNat k B) := by
    induction k generalizing A B with
    | zero => exact T.coconn_iso e ha
    | succ k ih =>
      rw [← iter] at ha ⊢
      exact ih ⟨C.shiftMap e.hom, C.shiftMap e.inv,
        by rw [← C.shiftMap_comp, e.hom_inv, C.shiftMap_id],
        by rw [← C.shiftMap_comp, e.inv_hom, C.shiftMap_id]⟩ ha
  constructor
  · apply (levels T).mpr
    intro n
    rw [iter]
    exact hx _
  · apply (levels T).mpr
    rintro (_ | n)
    · exact T.coconn_unshift _ (hx 0)
    · rw [← iter]
      exact transport n (revIso (C.shiftUnshift X)) (hx n)

lemma extension {f : C.Hom X Y} {g : C.Hom Y Z} {d : C.Hom Z (C.shift X)}
    (tr : C.DistTri f g d) (a : CoconnInf T X) (b : CoconnInf T Z) : CoconnInf T Y := by
  rw [test] at a b ⊢
  exact fun n W hw => C.distTri_ext_orth tr (a n W hw) (b n W hw)

lemma finite : ClosedUnderFinBiprod (CoconnInf T) := by
  intro xs S p h
  apply (test T).mpr
  intro n W hw f
  exact p.ext_zero f fun k => (test T).mp (h k) n W hw _

variable (hs : ShiftPreservesColim C) (hf : CompatFilteredColim T)
include hs hf

lemma filtered : ClosedUnderFilteredColim (CoconnInf T) := by
  intro d L c hd hc h
  apply (levels T).mpr
  intro n
  induction n generalizing d L with
  | zero => exact hf d L c hd hc fun i => (levels T).mp (h i) 0
  | succ n ih =>
    rw [← iter]
    have hd' : IsFiltered d.mapShift := by
      refine ⟨hd.1, hd.2.1, ?_⟩
      intro i j e e'
      obtain ⟨k, u, hu⟩ := hd.2.2 e e'
      refine ⟨k, u, ?_⟩
      dsimp only [Diagram.mapShift]
      rw [← C.shiftMap_comp, ← C.shiftMap_comp, hu]
    exact ih d.mapShift _ c.mapShift hd' (hs d L c hc).1 fun i => (shifts T _ (h i)).1

lemma coproduct : ClosedUnderCoprod (CoconnInf T) := by
  intro I objs S p h
  apply filtered T hs hf p.finDiag S p.colim p.isFilt p.isColim
  intro i
  apply finite T _ _ (p.biprods i)
  intro k
  simp only [List.get_eq_getElem, List.getElem_map]
  exact h _

lemma allColim : ClosedUnderAllColim (CoconnInf T) := by
  intro d L p h
  have a := coproduct T hs hf _ _ _ p.cop₁ fun i => by
    obtain ⟨j, hj⟩ := p.inDiag₁ i
    rw [hj]
    exact h j
  have b := coproduct T hs hf _ _ _ p.cop₂ fun i => by
    obtain ⟨j, hj⟩ := p.inDiag₂ i
    rw [hj]
    exact h j
  obtain ⟨_, tr⟩ := C.distTri_rotate p.tri
  exact extension T tr b (shifts T _ a).1

omit hs hf

lemma adjZero {F : StableFunctor C D} {R : StableFunctor D C}
    (j : StableAdjunction F R) (A : C.Obj) (B : D.Obj) :
    D.HomZero (F.obj A) B ↔ C.HomZero A (R.obj B) := by
  constructor
  · intro h f
    rw [← j.right_inv f, h (j.toLeft f), j.toRight_zero]
  · intro h f
    rw [← j.left_inv f, h (j.toRight f), j.toLeft_zero]

lemma completion (r : RightCompletionData T D) (s : ShiftPreservesColim C)
    (u : CompatFilteredColim T) (d : Diagram C) (L : C.Obj) (c : Cocone d L)
    (M : D.Obj) (m : Cocone (d.mapFunctor r.R) M) (hc : IsColimit c) (hm : IsColimit m) :
    ∃ (f : D.Hom M (r.R.obj L)) (g : D.Hom (r.R.obj L) M),
      D.comp f g = D.id (r.R.obj L) ∧ D.comp g f = D.id M := by
  obtain ⟨K, dk, p, a, b, e, hk, tr⟩ := r.colim_counit_tri d L c M m hc hm
  have kinf := allColim T s u dk K p hk
  have z := (adjZero r.adj (r.R.obj K) K).mp (r.F_left_orth _ K kinf) (D.id _)
  obtain ⟨i, hi, ih⟩ := D.distTri_zero_iso (r.R.map_distTri tr) z
  let v := r.unitIso M
  refine ⟨D.comp (r.R.map a) v.hom, D.comp v.inv i, ?_, ?_⟩
  · rw [D.comp_assoc, ← D.comp_assoc (r.R.map a), v.hom_inv, D.comp_id, hi]
  · rw [D.comp_assoc, ← D.comp_assoc v.inv, ih, D.comp_id, v.inv_hom]

lemma mapFilt (F : StableFunctor C D) {d : Diagram C} (h : IsFiltered d) :
    IsFiltered (d.mapFunctor F) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro i j e e'
  obtain ⟨k, u, hu⟩ := h.2.2 e e'
  refine ⟨k, u, ?_⟩
  dsimp only [Diagram.mapFunctor]
  rw [← F.map_comp, ← F.map_comp, hu]

lemma pullback (U : TStructure D) (F : StableFunctor C D) (hp : PreservesFilteredColim F)
    (hu : CompatFilteredColim U) {d : Diagram C} {L : C.Obj} {c : Cocone d L}
    (hd : IsFiltered d) (hc : IsColimit c) (h : ∀ i, U.coconn (F.obj (d.obj i))) :
    U.coconn (F.obj L) :=
  hu _ _ (c.mapFunctor F) (mapFilt F hd) (hp d L c hd hc) h

variable {A B : AbGroup}

lemma cancel {a b c : A.G} (h : A.add a b = A.add a c) : b = c := by
  have e := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at e

lemma mapZero (f : AbHom A B) : f.fn A.zero = B.zero := by
  apply cancel (a := f.fn A.zero)
  rw [← f.map_add, A.zero_add, B.add_comm, B.zero_add]

lemma mapNeg (f : AbHom A B) (a : A.G) : f.fn (A.neg a) = B.neg (f.fn a) := by
  apply cancel (a := f.fn a)
  rw [B.add_comm, ← f.map_add, A.add_left_neg, mapZero, B.add_comm, B.add_left_neg]

lemma mapMul (f : AbHom A B) (n : Nat) (x : A.G) :
    f.fn (A.nsmul n x) = B.nsmul n (f.fn x) := by
  induction n with
  | zero => exact mapZero f
  | succ n ih => rw [AbGroup.nsmul, AbGroup.nsmul, f.map_add, ih]

lemma mulAdd (n : Nat) (x y : A.G) :
    A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    simp only [AbGroup.nsmul, ih]
    rw [A.add_assoc, ← A.add_assoc (A.nsmul n y) x, A.add_comm (A.nsmul n y) x,
      A.add_assoc x, ← A.add_assoc]

lemma imageZero (f : AbHom A B) (ha : IsDivisible A) (hb : IsReduced B) (x : A.G) :
    f.fn x = B.zero := by
  let S : DivSubgroup B := {
    mem := fun y => ∃ a, f.fn a = y
    mem_zero := ⟨_, mapZero f⟩
    mem_add := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨A.add a b, by rw [f.map_add, h, k]⟩
    mem_neg := fun ⟨a, h⟩ => ⟨A.neg a, by rw [mapNeg, h]⟩
    div := fun ⟨a, h⟩ n hn => by
      obtain ⟨b, e⟩ := ha a n hn
      exact ⟨f.fn b, ⟨b, rfl⟩, by rw [← mapMul, e, h]⟩
  }
  exact hb S _ ⟨x, rfl⟩

lemma divExt (A B E : AbGroup) (i : AbHom A B) (p : AbHom B E)
    (ex : ∀ b, p.fn b = E.zero → ∃ a, i.fn a = b) (sur : ∀ c, ∃ b, p.fn b = c)
    (ha : IsDivisible A) (he : IsDivisible E) : IsDivisible B := by
  intro b n hn
  obtain ⟨c, hc⟩ := he (p.fn b) n hn
  obtain ⟨y, hy⟩ := sur c
  obtain ⟨a, h⟩ := ex (B.add (B.neg (B.nsmul n y)) b) (by
    rw [p.map_add, mapNeg, mapMul, hy, hc, E.add_left_neg])
  obtain ⟨x, hx⟩ := ha a n hn
  refine ⟨B.add (i.fn x) y, ?_⟩
  rw [mulAdd, ← mapMul, hx, h, B.add_comm _ b, B.add_assoc, B.add_left_neg,
    B.add_comm, B.zero_add]

lemma intMul (n : Nat) (x : Int) : abInt.nsmul n x = (n : Int) * x := by
  induction n with
  | zero => exact (Int.zero_mul x).symm
  | succ n ih =>
    change Int.add (abInt.nsmul n x) x = (↑(n+1) : Int) * x
    rw [ih, Nat.cast_add, Nat.cast_one, Int.add_mul, Int.one_mul]
    rfl

lemma reduced : IsReduced abInt := by
  intro S
  change ∀ x : Int, S.mem x → x = 0
  intro x hx
  obtain ⟨y, _, hy⟩ := S.div hx (x.natAbs + 1) (Nat.succ_pos _)
  have e := (intMul (x.natAbs + 1) y).symm.trans hy
  have h := congrArg Int.natAbs e
  erw [Int.natAbs_mul, Int.natAbs_natCast] at h
  by_cases z : Int.natAbs y = 0
  · rw [z, Nat.mul_zero] at h
    exact Int.natAbs_eq_zero.mp h.symm
  · have := Nat.mul_le_mul_left (x.natAbs + 1) (show 1 ≤ Int.natAbs y by omega)
    omega

lemma relTrans {p q r : QPair} (h : QRel p q) (g : QRel q r) : QRel p r := by
  simp only [QRel, Int.ofNat_eq_natCast] at *
  have nz : (q.2.val : Int) ≠ 0 := by have := q.2.property; omega
  apply mul_right_cancel₀ nz
  linear_combination (r.2.val : Int) * h + (p.2.val : Int) * g

lemma exactRel {p q : QPair} (h : Quot.mk QRel p = Quot.mk QRel q) : QRel p q := by
  let s : Setoid QPair := ⟨QRel, fun _ => rfl, fun e => Eq.symm e, relTrans⟩
  exact @Quotient.exact _ s p q h

lemma addComm (p q : QPair) : QRel (qPairAdd p q) (qPairAdd q p) := by
  simp only [QRel, qPairAdd, Int.ofNat_eq_natCast, Nat.cast_mul]
  ring

lemma addLeft {p q : QPair} (r : QPair) (h : QRel p q) :
    QRel (qPairAdd p r) (qPairAdd q r) := by
  simp only [QRel, qPairAdd, Int.ofNat_eq_natCast, Nat.cast_mul] at *
  linear_combination (r.2.val : Int)^2 * h

def plus : QCarrier → QCarrier → QCarrier :=
  Quot.lift₂ (fun p q => Quot.mk QRel (qPairAdd p q))
    (fun r p q h => Quot.sound
      (relTrans (addComm r p) (relTrans (addLeft r h) (addComm q r))))
    (fun _ _ r h => Quot.sound (addLeft r h))

def minus : QCarrier → QCarrier :=
  Quot.lift (fun p => Quot.mk QRel (qPairNeg p)) (by
    intro p q h
    apply Quot.sound
    simp only [QRel, qPairNeg, Int.neg_mul]
    exact congrArg Neg.neg h)

def rationals : AbGroup where
  G := QCarrier
  zero := Quot.mk QRel qPairZero
  add := plus
  neg := minus
  add_assoc := by
    intro x y z
    induction x using Quot.ind with | _ p =>
      induction y using Quot.ind with | _ q =>
        induction z using Quot.ind with | _ r =>
          apply Quot.sound
          simp only [QRel, qPairAdd, Int.ofNat_eq_natCast, Nat.cast_mul]
          ring
  zero_add := by
    intro x
    induction x using Quot.ind with | _ p =>
      apply Quot.sound
      simp [QRel, qPairAdd, qPairZero, mul_assoc]
  add_comm := by
    intro x y
    induction x using Quot.ind with | _ p =>
      induction y using Quot.ind with | _ q =>
        exact Quot.sound (addComm p q)
  add_left_neg := by
    intro x
    induction x using Quot.ind with | _ p =>
      apply Quot.sound
      simp [QRel, qPairAdd, qPairNeg, qPairZero]

lemma ratMul (n : Nat) (p : QPair) :
    rationals.nsmul n (Quot.mk QRel p) = Quot.mk QRel ((n : Int) * p.1, p.2) := by
  induction n with
  | zero =>
    apply Quot.sound
    simp [QRel, qPairZero]
  | succ n ih =>
    refine (congrArg (fun z => rationals.add z (Quot.mk QRel p)) ih).trans ?_
    apply Quot.sound
    simp only [QRel, qPairAdd, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_succ]
    ring

lemma divisible : IsDivisible rationals := by
  change ∀ x : Quot QRel, ∀ n : Nat, n > 0 → ∃ y, rationals.nsmul n y = x
  intro x n hn
  induction x using Quot.ind with | _ p =>
    refine ⟨Quot.mk QRel (p.1, ⟨n * p.2.val, Nat.mul_pos hn p.2.property⟩), ?_⟩
    refine (ratMul n (p.1, ⟨n * p.2.val, Nat.mul_pos hn p.2.property⟩)).trans ?_
    apply Quot.sound
    simp only [QRel, Int.ofNat_eq_natCast, Nat.cast_mul]
    ring

lemma nonzero : Quot.mk QRel qPairOne ≠ rationals.zero := by
  intro h
  have e : QRel qPairOne qPairZero := exactRel h
  exact (by decide : (1 : Int) ≠ 0) e

lemma notReduced : ¬ IsReduced rationals := by
  intro h
  let i : AbHom rationals rationals := ⟨id, fun _ _ => rfl⟩
  exact nonzero (imageZero i divisible h (Quot.mk QRel qPairOne))

lemma legStep (n : Nat) (a : abInt.G) :
    factLeg (n + 1) ((factTransition n).fn a) = factLeg n a := by
  apply Quot.sound
  change ((↑(n+1) : Int) * (show Int from a)) * (natFactSub n).val =
    (show Int from a) * (↑((n+1) * (natFactSub n).val) : Int)
  rw [Nat.cast_mul]
  ring

lemma legInj (n : Nat) (a b : Int) (h : factLeg n a = factLeg n b) : a = b := by
  have nz : Int.ofNat (natFactSub n).val ≠ 0 := by
    rw [Int.ofNat_eq_natCast]
    have := (natFactSub n).property
    omega
  exact Int.eq_of_mul_eq_mul_right nz (exactRel h)

def num (p : QPair) : Int := p.1 * (natFactSub (p.2.val - 1)).val

lemma represent (p : QPair) : Quot.mk QRel p = factLeg p.2.val (num p) := by
  rcases p with ⟨a, d, hd⟩
  cases d with
  | zero => omega
  | succ k =>
    apply Quot.sound
    change a * (↑((k+1) * (natFactSub k).val) : Int) =
      a * (natFactSub k).val * (↑(k+1) : Int)
    rw [Nat.cast_mul]
    ring

variable {E : AbGroup} (f : Nat → AbHom abInt E)
    (h : ∀ n a, (f (n + 1)).fn ((factTransition n).fn a) = (f n).fn a)
include h

lemma advance {n m : Nat} (le : n ≤ m) (a : Int) :
    ∃ b : Int, factLeg m b = factLeg n a ∧ (f m).fn b = (f n).fn a := by
  induction le with
  | refl => exact ⟨a, rfl, rfl⟩
  | @step m _ ih =>
    obtain ⟨b, hb, eb⟩ := ih
    exact ⟨(factTransition m).fn b, (legStep m b).trans hb, (h m b).trans eb⟩

lemma consistent {n m : Nat} {a b : Int} (e : factLeg n a = factLeg m b) :
    (f n).fn a = (f m).fn b := by
  obtain ⟨x, hx, ex⟩ := advance f h (Nat.le_add_right n m) a
  obtain ⟨y, hy, ey⟩ := advance f h (Nat.le_add_left m n) b
  have eq := legInj _ x y (hx.trans (e.trans hy.symm))
  subst y
  exact ex.symm.trans ey

lemma universal :
    ∃ u : QCarrier → E.G,
      (∀ n a, u (factLeg n a) = (f n).fn a) ∧
      (∀ v : QCarrier → E.G, (∀ n a, v (factLeg n a) = (f n).fn a) → ∀ q, v q = u q) := by
  let val : QPair → E.G := fun p => (f p.2.val).fn (num p)
  have resp : ∀ p q, QRel p q → val p = val q := by
    intro p q e
    exact consistent f h ((represent p).symm.trans ((Quot.sound e).trans (represent q)))
  let u : QCarrier → E.G := Quot.lift val resp
  have hu : ∀ n a, u (factLeg n a) = (f n).fn a := by
    intro n a
    exact consistent f h (represent (a, natFactSub n)).symm
  refine ⟨u, hu, ?_⟩
  intro v hv q
  induction q using Quot.ind with | _ p =>
    rw [represent p, hv, hu]

end MO402616

open MO402616

theorem OMA.solution : type_of% @OMA.S_mo_402616.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C T hs hf
    exact ⟨shifts T, fun tr => extension T tr, finite T, coproduct T hs hf, allColim T hs hf⟩
  · intro C D T r hs hf
    refine ⟨completion T r hs hf, ?_⟩
    intro U reflect Z hz
    have z := (adjZero r.adj Z (r.F.obj Z)).mp (r.F_left_orth _ _ (reflect Z hz))
    unfold StableCat.IsZero
    rw [← (r.unitIso Z).inv_hom, z (r.unitIso Z).hom, D.comp_zero]
  · intro C D P C' D' P' A B T A' B' U t
    have eq (Y : P.Obj) : T.coconn Y ↔ U.coconn (t.R_CD.obj Y) := by
      rw [t.coconn_CD_char, t.coconn_CDhat_char]
      constructor
      · intro h c d hc hd
        apply (adjZero t.adj_CD _ Y).mp
        rw [t.F_CD_box]
        exact h _ _ (t.F_C_pres_conn c hc) (t.F_D_pres_conn1 d hd)
      · intro h c d hc hd
        obtain ⟨a, ha, rfl⟩ := t.F_C_conn_surj c hc
        obtain ⟨b, hb, rfl⟩ := t.F_D_conn1_surj d hd
        rw [← t.F_CD_box]
        exact (adjZero t.adj_CD _ Y).mpr (h a b ha hb)
    refine ⟨eq, ?_⟩
    intro hu d L c hd hc h
    exact (eq L).mpr (pullback U _ t.R_CD_pres_filt hu hd hc fun i => (eq _).mp (h i))
  · intro C D T U t hu d L c hd hc h
    apply (t.detect L).mpr
    intro g
    exact pullback U _ (t.ev_pres_filt g) hu hd hc fun i => (t.detect _).mp (h i) g
  · refine ⟨?_, ?_, ?_, ?_, fun _ => Iff.rfl, ?_⟩
    · intro X Y hx hy f k
      constructor
      · intro x
        by_cases hk : k > 0
        · exact hy k hk _
        · have e := hx.1 (k-1) (by omega)
          have z : ∀ a : (X.fst k).G, a = (X.fst k).zero := by
            erw [← show k - 1 + 1 = k by omega]
            exact e
          rw [z x, mapZero]
      · intro y
        have e := hx.2 (k-1)
        have z : ∀ a : (X.snd k).G, a = (X.snd k).zero := by
          erw [← show k - 1 + 1 = k by omega]
          exact e
        rw [z y, mapZero]
    · intro n k hk x
      exact Subsingleton.elim (α := PUnit) _ _
    · exact ⟨(1 : Int), (by decide : (1 : Int) ≠ 0)⟩
    · intro I D L i sur h k hk x
      obtain ⟨j, a, rfl⟩ := sur k x
      rw [h j k hk a, mapZero]
    · intro X Y Z f g d tr hx hz k hk y
      obtain ⟨_, _, r, s, _, _, split⟩ := tr
      have e := split k y
      rw [hx k hk ((r.deg k).fn y), hz k hk ((g.deg k).fn y),
        mapZero, mapZero, (Y k).zero_add] at e
      exact e.symm
  · refine ⟨?_, divExt, reduced, ?_, ?_⟩
    · intro A B ha hb f k x
      by_cases hk : k > 1
      · exact hb.1 k hk _
      by_cases h : k = 1
      · subst k
        exact imageZero (f.deg 1) ha.2 hb.2 x
      have e := ha.1 (k-1) (by omega)
      have z : ∀ a : (A k).G, a = (A k).zero := by
        erw [← show k - 1 + 1 = k by omega]
        exact e
      rw [z x, mapZero]
    · refine ⟨?_, reduced⟩
      intro k hk
      unfold zGrIntAt
      rw [if_neg (show k ≠ 1 by omega)]
      intro x
      exact Subsingleton.elim (α := PUnit) _ _
    · exact ⟨rationals, rfl, rfl, fun _ _ => rfl, fun _ => rfl, divisible,
        notReduced, nonzero, legStep, fun _ f h => universal f h⟩
