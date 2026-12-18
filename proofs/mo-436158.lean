import OMAStatements.S_mo_436158
import Mathlib

open OMA.S_mo_436158

namespace CyclicProof

local instance (A : AbGrp) : Zero A.carrier := ⟨A.zero⟩
local instance (A : AbGrp) : Add A.carrier := ⟨A.add⟩
local instance (A : AbGrp) : Neg A.carrier := ⟨A.neg⟩
local instance (A : AbGrp) : AddCommGroup A.carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A C : AbGrp} {M N : MixedComplex} {n : ℕ}

lemma ms (f : AbHom A C) (x y : A.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := by
  simp only [sub_eq_add_neg]
  exact (f.map_add _ _).trans (congrArg (C.add _) (f.map_neg _))

lemma mz (f : AbHom A C) : f.toFun 0 = 0 := f.map_zero

lemma exactQ {X : Type} (v : X → A.carrier) (d : AbHom C A) (x y : X)
    (h : Quot.mk (fun a b => ∃ z, v a - v b = d.toFun z) x =
      Quot.mk _ y) : ∃ z, v x - v y = d.toFun z := by
  let s : Setoid X := {
    r := fun a b => ∃ z, v a - v b = d.toFun z
    iseqv := by
      constructor
      · intro a
        exact ⟨0, by rw [sub_self, mz]⟩
      · rintro a b ⟨z,hz⟩
        exact ⟨-z, by rw [show d.toFun (-z) = -d.toFun z from d.map_neg _, ← hz, neg_sub]⟩
      · rintro a b c ⟨u,hu⟩ ⟨w,hw⟩
        exact ⟨u+w, by rw [show d.toFun (u+w) = d.toFun u + d.toFun w from d.map_add _ _, ← hu, ← hw, sub_add_sub_cancel]⟩ }
  exact @Quotient.exact _ s x y h

def H (x : HHCycle M n) := Quot.mk (HHRel M n) x
def K (x : HCCycle M n) := Quot.mk (HCRel M n) x

lemma heq (x y : HHCycle M n) : H x = H y ↔
    ∃ z, hhVal x - hhVal y = (M.d n).toFun z :=
  ⟨exactQ hhVal (M.d n) x y, @Quot.sound _ (HHRel M n) x y⟩

lemma keq (x y : HCCycle M n) : K x = K y ↔
    ∃ z, hcVal x - hcVal y = (ccDHom M n).toFun z :=
  ⟨exactQ hcVal (ccDHom M n) x y, @Quot.sound _ (HCRel M n) x y⟩

lemma hz (x : HHCycle M n) : H x = hhZero M n ↔
    ∃ z, hhVal x = (M.d n).toFun z := by
  rw [show hhZero M n = H (hhZeroCycle M n) from rfl, heq,
    show hhVal (hhZeroCycle M n) = 0 by cases n <;> rfl, sub_zero]

lemma kz (x : HCCycle M n) : K x = hcZero M n ↔
    ∃ z, hcVal x = (ccDHom M n).toFun z := by
  rw [show hcZero M n = K (hcZeroCycle M n) from rfl, keq,
    show hcVal (hcZeroCycle M n) = 0 by cases n <;> rfl, sub_zero]

def b (M : MixedComplex) (n : ℕ) := compAbHom (M.B n) (ccHeadHom M n)

lemma bv (x : HCCycle M n) :
    hhVal (mapBCycle M n x) = (b M n).toFun (hcVal x) := by
  match n with
  | 0 | 1 | _+2 => rfl

lemma sv (x : HCCycle M (n+2)) :
    hcVal (mapSCycle M n x) = x.val.2 := by cases n <;> rfl

lemma anti (y : (ccGrp M (n+1)).carrier) :
    (M.d (n+1)).toFun ((b M (n+1)).toFun y) +
      (b M n).toFun ((ccDHom M n).toFun y) = 0 := by
  cases n with
  | zero => exact M.dB_Bd 0 y
  | succ k =>
    have head : (ccHeadHom M (k+1)).toFun ((ccDHom M (k+1)).toFun y) =
        (M.obj (k+1)).add ((M.d (k+1)).toFun y.1) ((b M k).toFun y.2) := by
      cases k <;> rfl
    change (M.obj (k+2)).add ((M.d (k+2)).toFun ((M.B (k+2)).toFun y.1))
      ((M.B (k+1)).toFun ((ccHeadHom M (k+1)).toFun _)) = _
    rw [head, (M.B _).map_add, show (M.B (k+1)).toFun ((b M k).toFun y.2) =
      (M.obj (k+2)).zero from M.B_sq k _, (M.obj _).add_zero]
    exact M.dB_Bd _ _

lemma top (x : HCCycle M (n+2)) :
    (M.d (n+1)).toFun x.val.1 + (b M n).toFun x.val.2 = 0 := by
  cases n with
  | zero => exact x.property
  | succ k => exact congrArg Prod.fst x.property

def joinC (x : HCCycle M n) (a : (M.obj (n+2)).carrier)
    (h : (M.d (n+1)).toFun a + (b M n).toFun (hcVal x) = 0) :
    HCCycle M (n+2) :=
  ⟨(a,hcVal x), by
    cases n with
    | zero => exact h
    | succ k => exact Prod.ext h x.property⟩

lemma bk (M : MixedComplex) (n : ℕ) (z : HC M n) :
    mapB M n z = hhZero M (n+1) ↔ ∃ y, mapS M n y = z := by
  constructor
  · induction z using Quot.ind with
    | _ x =>
      change H (mapBCycle M n x) = _ → _
      rw [hz, bv]
      rintro ⟨a,ha⟩
      let u := joinC x (-a) (by
        rw [ha, show (M.d (n+1)).toFun (-a) = - (M.d (n+1)).toFun a from (M.d _).map_neg _, neg_add_cancel])
      refine ⟨K u, ?_⟩
      change K (mapSCycle M n u) = K x
      rw [keq, sv]
      exact ⟨0, by change hcVal x - hcVal x = _; rw [sub_self, mz]⟩
  · rintro ⟨y,rfl⟩
    induction y using Quot.ind with
    | _ x =>
      change H (mapBCycle M n (mapSCycle M n x)) = _
      rw [hz, bv, sv]
      exact ⟨-x.val.1, by
        rw [show (M.d (n+1)).toFun (-x.val.1) = - (M.d (n+1)).toFun x.val.1 from (M.d _).map_neg _]
        exact eq_neg_of_add_eq_zero_right (top x)⟩

lemma sk (M : MixedComplex) (n : ℕ) (y : HC M (n+2)) :
    mapS M n y = hcZero M n ↔ ∃ x, mapI M (n+2) x = y := by
  constructor
  · induction y using Quot.ind with
    | _ x =>
      change K (mapSCycle M n x) = _ → _
      rw [kz, sv]
      rintro ⟨z,hz'⟩
      have h := top x
      rw [hz'] at h
      let a : HHCycle M (n+2) := ⟨x.val.1 - (b M (n+1)).toFun z, by
        rw [ms]
        apply sub_eq_zero.mpr
        exact add_right_cancel (h.trans (anti z).symm)⟩
      refine ⟨H a, Eq.symm ((keq x (mapICycle M (n+2) a)).mpr ⟨(0,z), ?_⟩)⟩
      apply Prod.ext
      · change x.val.1 - (x.val.1 - (b M (n+1)).toFun z) =
          (M.d (n+2)).toFun 0 + (b M (n+1)).toFun z
        rw [mz, zero_add, sub_sub_cancel]
      · change x.val.2 - (0 : (ccGrp M n).carrier) = (ccDHom M n).toFun z
        rw [sub_zero, hz']
  · rintro ⟨x,rfl⟩
    induction x using Quot.ind with
    | _ a =>
      apply (kz (mapSCycle M n (mapICycle M (n+2) a))).mpr
      rw [sv]
      exact ⟨0, (mz _).symm⟩

lemma ik (M : MixedComplex) (n : ℕ) (x : HH M (n+1)) :
    mapI M (n+1) x = hcZero M (n+1) ↔ ∃ z, mapB M n z = x := by
  constructor
  · induction x using Quot.ind with
    | _ a =>
      change K (mapICycle M (n+1) a) = _ → _
      rw [kz]
      rintro ⟨y,hy⟩
      have hd : hhVal a = (M.d (n+1)).toFun y.1 + (b M n).toFun y.2 := by
        cases n with
        | zero => exact hy
        | succ k => exact congrArg Prod.fst hy
      have ht : ∃ t : HCCycle M n, hcVal t = y.2 := by
        cases n with
        | zero => exact ⟨y.2,rfl⟩
        | succ k => exact ⟨⟨y.2, (congrArg Prod.snd hy).symm⟩,rfl⟩
      obtain ⟨t,ht⟩ := ht
      refine ⟨K t, Eq.symm ((heq a (mapBCycle M n t)).mpr ⟨y.1, ?_⟩)⟩
      rw [bv, ht, hd, add_sub_cancel_right]
  · rintro ⟨z,rfl⟩
    induction z using Quot.ind with
    | _ t =>
      apply (kz (mapICycle M (n+1) (mapBCycle M n t))).mpr
      refine ⟨(0,hcVal t), ?_⟩
      have h : hhVal (mapBCycle M n t) =
          (M.d (n+1)).toFun 0 + (b M n).toFun (hcVal t) := by
        rw [mz, zero_add, bv]
      cases n with
      | zero => exact h
      | succ k => exact Prod.ext h t.property.symm

lemma i0 (M : MixedComplex) : IsBijective (mapI M 0) := by
  constructor
  · intro x y
    induction x using Quot.ind
    induction y using Quot.ind
    exact fun h => h
  · intro y
    induction y using Quot.ind with
    | _ a => exact ⟨@H M 0 a,rfl⟩

lemma i1 (M : MixedComplex) (y : HC M 1) : ∃ x, mapI M 1 x = y := by
  induction y using Quot.ind with
  | _ a => exact ⟨@H M 1 a,rfl⟩

def diffC (x y : HCCycle M n) : HCCycle M n := by
  cases n with
  | zero => exact (hcVal x - hcVal y)
  | succ k =>
    exact ⟨x.val - y.val, by
      rw [ms, x.property, y.property]
      exact sub_self _⟩

lemma dv (x y : HCCycle M n) :
    hcVal (diffC x y) = hcVal x - hcVal y := by cases n <;> rfl

lemma dc {x y u v : HCCycle M n} (hx : K x = K u) (hy : K y = K v) :
    K (diffC x y) = K (diffC u v) := by
  obtain ⟨a,ha⟩ := (keq _ _).mp hx
  obtain ⟨c,hc⟩ := (keq _ _).mp hy
  apply (keq _ _).mpr
  exact ⟨a-c, by rw [dv, dv, ms, ← ha, ← hc]; abel⟩

def diff (x y : HC M n) : HC M n :=
  Quot.liftOn₂ x y (fun a c => K (diffC a c))
    (fun _ _ _ h => dc rfl (Quot.sound h))
    (fun _ _ _ h => dc (Quot.sound h) rfl)

lemma dz (x y : HC M n) : diff x y = hcZero M n ↔ x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ c =>
      change K (diffC a c) = _ ↔ K a = K c
      rw [kz, dv, keq]

lemma dd (x y : HC M n) : diff x (diff x y) = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ c =>
      apply (keq (diffC a (diffC a c)) c).mpr
      exact ⟨0, by rw [dv,dv,sub_sub_cancel,sub_self,mz]⟩

lemma sd (x y : HC M (n+2)) :
    mapS M n (diff x y) = diff (mapS M n x) (mapS M n y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ c =>
      apply (keq (mapSCycle M n (diffC a c))
        (diffC (mapSCycle M n a) (mapSCycle M n c))).mpr
      rw [sv,dv,sv,sv]
      exact ⟨0, by change a.val.2 - c.val.2 - (a.val.2 - c.val.2) = _; rw [sub_self,mz]⟩

variable (f : MixedMor M N)

lemma fv (x : HCCycle M n) :
    hcVal (mapHCCycle f n x) = (mapCCHom f n).toFun (hcVal x) := by
  cases n <;> rfl

lemma fd (x y : HC M n) :
    mapHC f n (diff x y) = diff (mapHC f n x) (mapHC f n y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ c =>
      apply (keq (mapHCCycle f n (diffC a c))
        (diffC (mapHCCycle f n a) (mapHCCycle f n c))).mpr
      exact ⟨0, by rw [fv,dv,dv,fv,fv,ms,sub_self,mz]⟩

lemma fz (n : ℕ) : mapHC f n (hcZero M n) = hcZero N n := by
  rw [← (dz (hcZero M n) _).mpr rfl, fd, dz]

lemma fi (x : HH M n) :
    mapHC f n (mapI M n x) = mapI N n (mapHH f n x) := by
  induction x using Quot.ind with
  | _ a =>
    match n with
    | 0 | 1 => rfl
    | k+2 =>
      apply congrArg (@K N (k+2))
      apply Subtype.ext
      exact Prod.ext rfl (mapCCHom f k).map_zero

lemma fs (x : HC M (n+2)) :
    mapHC f n (mapS M n x) = mapS N n (mapHC f (n+2) x) := by
  induction x using Quot.ind
  cases n <;> rfl

lemma fb (x : HC M n) :
    mapHH f (n+1) (mapB M n x) = mapB N n (mapHC f n x) := by
  induction x using Quot.ind with
  | _ a =>
    apply congrArg (@H N (n+1))
    apply Subtype.ext
    match n with
    | 0 => exact f.comm_B 0 a
    | 1 => exact f.comm_B 1 a.val
    | k+2 => exact f.comm_B (k+2) a.val.1

lemma reflectI (q : IsQuasiIso f) (s : IsBijective (mapHC f n))
    (x : HH M (n+1)) (h : mapHC f (n+1) (mapI M (n+1) x) = hcZero N (n+1)) :
    mapI M (n+1) x = hcZero M (n+1) := by
  rw [fi, ik] at h
  obtain ⟨z,hz'⟩ := h
  obtain ⟨w,rfl⟩ := s.2 z
  exact (ik M n x).mpr ⟨w, (q _).1 _ _ ((fb f w).trans hz')⟩

lemma recover (q : IsQuasiIso f) (n : ℕ) : IsBijective (mapHC f n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro x y h
      rw [← dz]
      have hd : mapHC f n (diff x y) = hcZero N n := by rw [fd, dz, h]
      generalize diff x y = z at *
      match n with
      | 0 =>
        obtain ⟨a,rfl⟩ := (i0 M).2 z
        rw [fi] at hd
        have h0 : mapI N 0 (mapHH f 0 (hhZero M 0)) = hcZero N 0 := by
          rw [← fi, show mapI M 0 (hhZero M 0) = hcZero M 0 from rfl, fz]
        rw [(q 0).1 _ _ ((i0 N).1 _ _ (hd.trans h0.symm))]
        rfl
      | 1 =>
        obtain ⟨a,rfl⟩ := i1 M z
        exact reflectI f q (ih 0 (by decide)) a hd
      | k+2 =>
        have hs : mapS M k z = hcZero M k := by
          apply (ih k (by omega)).1
          rw [fs,hd,fz]
          exact (sk N k _).mpr ⟨hhZero N _,rfl⟩
        obtain ⟨a,rfl⟩ := (sk M k z).mp hs
        exact reflectI f q (ih (k+1) (by omega)) a hd
    · intro y
      have lift : ∀ a : HH N n, ∃ x, mapHC f n x = mapI N n a := by
        intro a
        obtain ⟨w,rfl⟩ := (q n).2 a
        exact ⟨mapI M n w,fi f w⟩
      match n with
      | 0 =>
        obtain ⟨a,rfl⟩ := (i0 N).2 y
        exact lift a
      | 1 =>
        obtain ⟨a,rfl⟩ := i1 N y
        exact lift a
      | k+2 =>
        obtain ⟨z,hz'⟩ := (ih k (by omega)).2 (mapS N k y)
        have hb : mapB M k z = hhZero M (k+1) := by
          apply (q _).1
          rw [fb,hz', (bk N k _).mpr ⟨y,rfl⟩]
          symm
          apply (hz (mapHHCycle f (k+1) (hhZeroCycle M (k+1)))).mpr
          exact ⟨0, ((f.f _).map_zero).trans (N.d _).map_zero.symm⟩
        obtain ⟨u,rfl⟩ := (bk M k z).mp hb
        have hs : mapS N k (diff (mapHC f (k+2) u) y) = hcZero N k := by
          rw [sd, dz, ← fs,hz']
        obtain ⟨a,ha⟩ := (sk N k _).mp hs
        obtain ⟨w,hw⟩ := lift a
        exact ⟨diff u w, by rw [fd,hw,ha,dd]⟩

lemma trivialHH (R : AbGrp) (n : ℕ) (x : HH (trivialMixed R) (n+1)) :
    x = hhZero (trivialMixed R) (n+1) := by
  induction x using Quot.ind with
  | _ a => exact (hz a).mpr ⟨0,rfl⟩

lemma periodic (R : AbGrp) (n : ℕ) : IsBijective (mapS (trivialMixed R) n) := by
  let T := trivialMixed R
  constructor
  · intro x y h
    have hs : mapS T n (diff x y) = hcZero T n := by
      rw [sd,dz]
      exact h
    obtain ⟨a,ha⟩ := (sk T n _).mp hs
    rw [trivialHH R (n+1) a] at ha
    exact (dz x y).mp ha.symm
  · intro z
    exact (bk T n z).mp (trivialHH R n _)

lemma evenC (R : AbGrp) (k : ℕ) :
    ∃ e : HC (trivialMixed R) (2*k) → R.carrier, IsBijective e := by
  induction k with
  | zero =>
    let T := trivialMixed R
    let e : HC T 0 → R.carrier := Quot.lift (fun x : HCCycle T 0 => (x : R.carrier))
      (by
        rintro x y ⟨z,h⟩
        exact sub_eq_zero.mp (show @Sub.sub R.carrier _ x y = 0 from h))
    refine ⟨e,?_,?_⟩
    · intro x y
      induction x using Quot.ind with
      | _ a =>
        induction y using Quot.ind with
        | _ c => exact fun h => congrArg (@K T 0) h
    · intro y
      exact ⟨@K T 0 y,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    obtain ⟨e,he⟩ := ih
    have p := periodic R (2*k)
    refine ⟨fun x => e (mapS (trivialMixed R) (2*k) x),
      fun x y h => p.1 x y (he.1 _ _ h), ?_⟩
    intro y
    obtain ⟨z,rfl⟩ := he.2 y
    obtain ⟨w,rfl⟩ := p.2 z
    exact ⟨w,rfl⟩

def zeroMor (M : MixedComplex) : MixedMor M M where
  f := fun _ => zeroAbHom _ _
  comm_d := fun n _ => (M.d n).map_zero.symm
  comm_B := fun n _ => (M.B n).map_zero.symm

lemma zeroCC (M : MixedComplex) (n : ℕ) (x : (ccGrp M n).carrier) :
    (mapCCHom (zeroMor M) n).toFun x = (ccGrp M n).zero := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | k+2 => exact Prod.ext rfl (ih k (by omega) x.2)

lemma zeroHC (M : MixedComplex) (n : ℕ) (x : HC M n) :
    mapHC (zeroMor M) n x = hcZero M n := by
  induction x using Quot.ind with
  | _ a =>
    apply (kz (mapHCCycle (zeroMor M) n a)).mpr
    rw [fv,zeroCC]
    exact ⟨0,(ccDHom M n).map_zero.symm⟩

def base (M : MixedComplex) (n : ℕ) : AlgTC M (zeroMor M) n :=
  ⟨hcZero M n,zeroHC M n _⟩

lemma uniqueTC (x : AlgTC M (zeroMor M) n) : base M n = x :=
  Subtype.ext ((zeroHC M n x.val).symm.trans x.property)

def integers : AbGrp where
  carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm

def constantZ : MixedComplex where
  obj := fun _ => integers
  d := fun _ => zeroAbHom _ _
  B := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl
  B_sq := fun _ _ => rfl
  dB_Bd := fun _ _ => rfl
  dB_zero := fun _ => rfl

lemma distinct : ∃ x y : HC constantZ 1, x ≠ y := by
  let a : HCCycle constantZ 1 := ⟨(1 : ℤ),rfl⟩
  refine ⟨K a,hcZero constantZ 1,?_⟩
  intro h
  obtain ⟨z,hz'⟩ := (kz a).mp h
  exact one_ne_zero (show (1 : ℤ) = 0 from hz')

end CyclicProof

open CyclicProof

theorem OMA.solution : type_of% @OMA.S_mo_436158.main := by
  refine ⟨fun M => ⟨i0 M, i1 M, ik M 0, fun n => ⟨sk M n, bk M n, ik M n⟩⟩,
    fun _ _ f => recover f, ?_, ?_⟩
  · intro R k
    refine ⟨evenC R k, ?_⟩
    rw [Nat.mul_succ]
    exact trivialHH R (2*k+1)
  · let T := trivialMixed unitAbGrp
    refine ⟨T, constantZ, zeroMor T, zeroMor constantZ, ?_, ?_, distinct⟩
    · intro n
      exact ⟨fun _ => base constantZ n,
        fun x y _ => (uniqueTC x).symm.trans (uniqueTC y),
        fun y => ⟨base T n, uniqueTC y⟩⟩
    · intro x y
      obtain ⟨a,rfl⟩ := i1 T x
      obtain ⟨c,rfl⟩ := i1 T y
      exact congrArg (mapI T 1) ((trivialHH unitAbGrp 0 a).trans (trivialHH unitAbGrp 0 c).symm)
