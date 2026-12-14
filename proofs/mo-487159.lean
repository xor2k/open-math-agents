import OMAStatements.S_mo_487159
import Mathlib

open OMA.S_mo_487159
namespace Comparison
variable {k : Type} [Field k] {U W : VecSpace k}

lemma mz (f : LinMap U W) : f.fn U.zero = W.zero := by
  have h := f.map_add U.zero U.zero
  rw [U.zero_add] at h
  exact (W.zero_add _).symm.trans (by
    rw [← W.neg_add_cancel (f.fn U.zero), W.add_assoc, ← h, W.neg_add_cancel])

lemma cancel (W : VecSpace k) (x : W.carrier) : W.add x (W.neg x) = W.zero := by
  rw [W.add_comm, W.neg_add_cancel]

lemma mn (f : LinMap U W) (x) : f.fn (U.neg x) = W.neg (f.fn x) := by
  calc
    _ = W.add (f.fn (U.neg x)) W.zero := (W.add_zero _).symm
    _ = _ := by
      rw [← cancel W (f.fn x), ← W.add_assoc, ← f.map_add, U.neg_add_cancel, mz, W.zero_add]

lemma poly (f : LinMap U W) (u : LinMap U U) (w : LinMap W W)
    (h : ∀ x, f.fn (u.fn x) = w.fn (f.fn x)) (l : List k) (x) :
    f.fn ((linEvalPoly u l).fn x) = (linEvalPoly w l).fn (f.fn x) := by
  induction l with
  | nil => exact mz f
  | cons c l ih =>
    simp only [linEvalPoly, linAdd, linSmul, linId, linComp, f.map_add, f.map_smul, h, ih]

lemma power (f : LinMap U W) (u : LinMap U U) (w : LinMap W W)
    (h : ∀ x, f.fn (u.fn x) = w.fn (f.fn x)) (m : ℕ) (x) :
    f.fn ((linPow u m).fn x) = (linPow w m).fn (f.fn x) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [linPow, linComp, h, ih]

variable {C : AugChainComplex k}
structure Split (C : AugChainComplex k) where
  p : ∀ n, LinMap (C.C n) (C.C n)
  idem : ∀ n x, (p n).fn ((p n).fn x) = (p n).fn x
  comm : ∀ n x, (C.d n).fn ((p (n+1)).fn x) = (p n).fn ((C.d n).fn x)
  v : LinMap C.V C.V
  aug : ∀ x, C.aug.fn ((p 0).fn x) = v.fn (C.aug.fn x)

variable (E : Split C)
def fixed (n : ℕ) : VecSpace k where
  carrier := {x // (E.p n).fn x = x}
  zero := ⟨_, mz _⟩
  add x y := ⟨(C.C n).add x.val y.val, by rw [(E.p n).map_add, x.property, y.property]⟩
  neg x := ⟨(C.C n).neg x.val, by rw [mn, x.property]⟩
  smul c x := ⟨(C.C n).smul c x.val, by rw [(E.p n).map_smul, x.property]⟩
  add_assoc a b c := Subtype.ext ((C.C n).add_assoc _ _ _)
  zero_add a := Subtype.ext ((C.C n).zero_add _)
  add_zero a := Subtype.ext ((C.C n).add_zero _)
  neg_add_cancel a := Subtype.ext ((C.C n).neg_add_cancel _)
  add_comm a b := Subtype.ext ((C.C n).add_comm _ _)
  smul_add c a b := Subtype.ext ((C.C n).smul_add _ _ _)
  add_smul c d a := Subtype.ext ((C.C n).add_smul _ _ _)
  mul_smul c d a := Subtype.ext ((C.C n).mul_smul _ _ _)
  one_smul a := Subtype.ext ((C.C n).one_smul _)

def subC : AugChainComplex k where
  C := fixed E
  d n := {
    fn := fun x => ⟨(C.d n).fn x.val, by rw [← E.comm, x.property]⟩
    map_add := fun x y => Subtype.ext ((C.d n).map_add _ _)
    map_smul := fun c x => Subtype.ext ((C.d n).map_smul _ _) }
  d_sq n x := Subtype.ext (C.d_sq n x.val)
  V := C.V
  aug := {
    fn := fun x => C.aug.fn x.val
    map_add := fun x y => C.aug.map_add _ _
    map_smul := fun c x => C.aug.map_smul _ _ }
  aug_d x := C.aug_d x.val

def inc : ChainMap (subC E) C where
  f n := ⟨fun x => x.val, fun _ _ => rfl, fun _ _ => rfl⟩
  comm_d _ _ := rfl
  fV := linId _
  comm_aug _ := rfl

def pr : ChainMap C (subC E) where
  f n := ⟨fun x => ⟨_, E.idem n x⟩, fun _ _ => Subtype.ext ((E.p n).map_add _ _),
    fun _ _ => Subtype.ext ((E.p n).map_smul _ _)⟩
  comm_d n x := Subtype.ext (E.comm n x).symm
  fV := E.v
  comm_aug x := (E.aug x).symm

lemma ret (n) (x : ((subC E).C n).carrier) :
    ((pr E).f n).fn (((inc E).f n).fn x) = x := Subtype.ext x.property

lemma transfer (hc : IsExactAug C) (n) (x : ((subC E).C (n+1)).carrier)
    (hx : ((subC E).d n).fn x = ((subC E).C n).zero) :
    ∃ y, ((subC E).d (n+1)).fn y = x := by
  obtain ⟨y, hy⟩ := hc.2.2 n (((inc E).f _).fn x) (by
    rw [← (inc E).comm_d, hx, mz])
  exact ⟨((pr E).f _).fn y, by rw [← (pr E).comm_d, hy, ret]⟩

def vec (k X : Type) [Field k] [AddCommGroup X] [Module k X] : VecSpace k where
  carrier := X
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul k

variable (k)
def alg : LieAlg k where
  space := vec k (k × k × k)
  bracket x y := (x.2.1*y.2.2-y.2.1*x.2.2,
    2*(x.1*y.2.1-y.1*x.2.1), 2*(y.1*x.2.2-x.1*y.2.2))
  bracket_add_left := by simp [vec, Prod.ext_iff]; intros; exact ⟨by ring, by ring, by ring⟩
  bracket_add_right := by simp [vec, Prod.ext_iff]; intros; exact ⟨by ring, by ring, by ring⟩
  bracket_smul_left := by simp [vec, Prod.ext_iff]; intros; exact ⟨by ring, by ring, by ring⟩
  bracket_smul_right := by simp [vec, Prod.ext_iff]; intros; exact ⟨by ring, by ring, by ring⟩
  bracket_self := by intros; simp [vec, Prod.ext_iff]
  jacobi := by simp [vec, Prod.ext_iff]; intros; exact ⟨by ring, by ring, by ring⟩

def std : LieMod (alg k) where
  space := vec k (k × k)
  act x v := (x.1*v.1+x.2.1*v.2, x.2.2*v.1-x.1*v.2)
  act_add_left := by simp [alg, vec, Prod.ext_iff]; intros; constructor <;> ring
  act_add_right := by simp [alg, vec, Prod.ext_iff]; intros; constructor <;> ring
  act_smul_left := by simp [alg, vec, Prod.ext_iff]; intros; constructor <;> ring
  act_smul_right := by simp [alg, vec, Prod.ext_iff]; intros; constructor <;> ring
  act_bracket := by simp [alg, vec, Prod.ext_iff]; intros; constructor <;> ring

def seqM : LieMod (alg k) where
  space := vec k (ℤ → k)
  act x v := fun i => x.1*(1+2*(i:k))*v i + x.2.1*(i:k)^2*v (i-1) + -x.2.2*v (i+1)
  act_add_left := by simp only [alg, vec]; intros; funext i; simp; ring
  act_add_right := by simp only [alg, vec]; intros; funext i; simp; ring
  act_smul_left := by simp only [alg, vec]; intros; funext i; simp; ring
  act_smul_right := by simp only [alg, vec]; intros; funext i; simp; ring
  act_bracket := by simp only [alg, vec]; intros; funext i; simp; ring

def trivialM : LieMod (alg k) where
  space := vec k k
  act _ _ := (0 : k)
  act_add_left := by intros; simp [vec]
  act_add_right := by intros; simp [vec]
  act_smul_left := by intros; simp [vec]
  act_smul_right := by intros; simp [vec]
  act_bracket := by intros; simp [vec]

def res : AugChainComplex k where
  C _ := vec k (k × k)
  d _ := ⟨fun x => (x.2, 0), by simp [vec], by simp [vec]⟩
  d_sq _ _ := rfl
  V := vec k k
  aug := ⟨fun x => x.2, fun _ _ => rfl, fun _ _ => rfl⟩
  aug_d _ := rfl

lemma exactRes : IsExactAug (res k) := by
  refine ⟨fun v => ⟨(0,v), rfl⟩, ?_, ?_⟩
  · rintro ⟨x,y⟩ hy
    exact ⟨(0,x), Prod.ext rfl (Eq.symm hy)⟩
  · rintro n ⟨x,y⟩ hy
    exact ⟨(0,x), Prod.ext rfl (congrArg Prod.fst hy).symm⟩

def alt (X : VecSpace k) : ℕ → LinMap X X
  | 0 => linId X
  | 1 => linZero X X
  | n+2 => alt X n

lemma alternating (X : VecSpace k) (n : ℕ) :
    (alt k X n = linId X ∧ alt k X (n+1) = linZero X X) ∨
    (alt k X n = linZero X X ∧ alt k X (n+1) = linId X) := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    rw [alt]
    exact ih.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

def ac (X : VecSpace k) : AugChainComplex k where
  C _ := X
  d := alt k X
  d_sq n x := by rcases alternating k X n with h|h <;> rw [h.1,h.2] <;> rfl
  V := X
  aug := linZero X X
  aug_d _ := rfl

lemma acyclic (X : VecSpace k) : IsAcyclic (ac k X) := by
  refine ⟨fun x => ⟨x,rfl⟩, ?_⟩
  intro n x hx
  change (alt k X n).fn x = X.zero at hx
  change ∃ y, (alt k X (n+1)).fn y = x
  rcases alternating k X n with h|h
  · rw [h.1] at hx
    rw [h.2]
    exact ⟨x,hx.symm⟩
  · rw [h.2]
    exact ⟨x,rfl⟩

variable {k}
lemma onePoly (X : VecSpace k) (z : LinMap X X) (x) :
    (linEvalPoly z [1]).fn x = x := by
  change X.add (X.smul 1 x) (z.fn X.zero) = x
  rw [mz, X.one_smul, X.add_zero]

def scalarSplit (D : AugChainComplex k) (c : k) : CentralSplittingData D where
  z n := linSmul c (linId _)
  comm_d n x := ((D.d n).map_smul c x).symm
  chi := c
  comm_aug x := D.aug.map_smul c x
  m := 1
  hm := le_rfl
  q := [1]
  a := []
  b := [1]
  annihil n x := cancel (D.C n) _
  bezout n x := by
    let z := linSmul c (linId (D.C n))
    change (D.C n).add (D.C n).zero ((linEvalPoly z [1]).fn ((linEvalPoly z [1]).fn x)) = x
    rw [onePoly, onePoly, (D.C n).zero_add]

def ident (D : AugChainComplex k) : ChainMap D D :=
  ⟨fun _ => linId _, fun _ _ => rfl, linId _, fun _ => rfl⟩

def retract (D : AugChainComplex k) : ChainSDR D D where
  incl := ident D
  proj := ident D
  h _ := linZero _ _
  proj_incl _ _ := rfl
  homotopy_zero x := (cancel _ x).trans (mz (D.d 0)).symm
  homotopy_succ n x := by
    simp only [ident, linId, linZero, cancel, mz, (D.C (n+1)).add_zero]
  h_incl _ _ := rfl
  proj_h _ _ := rfl

end Comparison
open Comparison
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_487159.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ C S
    let T := fun n => linSub (S.z n) (linSmul S.chi (linId (C.C n)))
    let P := fun n => linPow (T n) S.m
    let L := fun n => linEvalPoly (S.z n)
    let p := fun n => linComp (L n S.b) (L n S.q)
    let r := fun n => linComp (L n S.a) (P n)
    have bez : ∀ n x, (C.C n).add ((r n).fn x) ((p n).fn x) = x := S.bezout
    have ann : ∀ n x, (P n).fn ((L n S.q).fn x) = (C.C n).zero := S.annihil
    have pc (n) : ∀ x, (P n).fn ((S.z n).fn x) = (S.z n).fn ((P n).fn x) := by
      intro x
      symm
      apply power (S.z n) (T n) (T n) _ S.m
      intro y
      simp only [T, linSub, linSmul, linId, (S.z n).map_add, mn, (S.z n).map_smul]
    have lc (n l) : ∀ x, (L n l).fn ((S.z n).fn x) = (S.z n).fn ((L n l).fn x) :=
      fun x => (poly (S.z n) _ (S.z n) (fun _ => rfl) l x).symm
    have pp (n x) : (P n).fn ((p n).fn x) = (C.C n).zero := by
      change (P n).fn ((linEvalPoly (S.z n) S.b).fn ((L n S.q).fn x)) = _
      rw [poly _ _ _ (pc n), ann, mz]
    have qr (n x) : (L n S.q).fn ((r n).fn x) = (C.C n).zero := by
      change (linEvalPoly (S.z n) S.q).fn ((L n S.a).fn ((P n).fn x)) = _
      rw [← poly _ _ _ (lc n S.a), ← poly _ _ _ (pc n)]
      change (L n S.a).fn ((P n).fn ((L n S.q).fn x)) = _
      rw [ann, mz]
    have rp (n x) : (r n).fn ((p n).fn x) = (C.C n).zero := by
      change (L n S.a).fn ((P n).fn _) = _
      rw [pp, mz]
    have pr0 (n x) : (p n).fn ((r n).fn x) = (C.C n).zero := by
      change (L n S.b).fn ((L n S.q).fn _) = _
      rw [qr, mz]
    have ra (x) : C.aug.fn ((r 0).fn x) = C.V.zero := by
      let F := linSmul S.chi (linId C.V)
      have h : ∀ y, C.aug.fn ((T 0).fn y) = C.V.zero := by
        intro y
        simp only [T, linSub, linSmul, linId, C.aug.map_add, mn, C.aug.map_smul,
          S.comm_aug, cancel]
      change C.aug.fn ((linEvalPoly (S.z 0) S.a).fn ((linPow (T 0) S.m).fn x)) = _
      rw [poly C.aug _ F S.comm_aug]
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt S.hm)
      rw [hj, linPow]
      simp only [linComp, h, mz]
    have pa (x) : C.aug.fn ((p 0).fn x) = C.aug.fn x := by
      have h := congrArg C.aug.fn (bez 0 x)
      rw [C.aug.map_add, ra, C.V.zero_add] at h
      exact h
    have dc (n) := fun x => (S.comm_d n x).symm
    let B : Split C := {
      p := p
      idem := fun n x => by
        have h := bez n ((p n).fn x)
        rwa [rp, (C.C n).zero_add] at h
      comm := fun n x => by
        simp only [p, L, linComp, poly _ _ _ (dc n)]
      v := linId _
      aug := pa }
    let A : Split C := {
      p := r
      idem := fun n x => by
        have h := bez n ((r n).fn x)
        rwa [pr0, (C.C n).add_zero] at h
      comm := fun n x => by
        have ht : ∀ y, (C.d n).fn ((T (n+1)).fn y) = (T n).fn ((C.d n).fn y) := by
          intro y
          simp only [T, linSub, linSmul, linId, (C.d n).map_add, mn, (C.d n).map_smul, dc]
        simp only [r, L, P, linComp, poly _ _ _ (dc n), power _ _ _ ht]
      v := linZero _ _
      aug := ra }
    have az (x : ((subC A).C 0).carrier) : C.aug.fn (((inc A).f 0).fn x) = C.V.zero :=
      (congrArg C.aug.fn x.property).symm.trans (ra x.val)
    have cross (n) (x : ((subC B).C n).carrier) :
        ((pr A).f n).fn (((inc B).f n).fn x) = ((subC A).C n).zero :=
      Subtype.ext ((congrArg (r n).fn x.property).symm.trans (rp n x.val))
    refine ⟨subC B, subC A, inc B, pr B, inc A, pr A, rfl, ret B, ret A, cross,
      fun n x => Subtype.ext ((congrArg (p n).fn x.property).symm.trans (pr0 n x.val)),
      fun n x => ((C.C n).add_comm _ _).trans (bez n x), fun _ _ => rfl,
      fun n x => (congrArg (P n).fn x.property).symm.trans (pp n x.val),
      fun n x => (congrArg (L n S.q).fn x.property).symm.trans (qr n x.val),
      pa, az, ?_, ?_⟩
    · intro hc
      refine ⟨⟨?_, ?_, transfer B hc⟩, ?_, transfer A hc⟩
      · intro v
        obtain ⟨x,hx⟩ := hc.1 v
        exact ⟨((pr B).f 0).fn x, (pa x).trans hx⟩
      · intro x hx
        obtain ⟨y,hy⟩ := hc.2.1 (((inc B).f 0).fn x) hx
        exact ⟨((pr B).f 1).fn y, by rw [← (pr B).comm_d, hy, ret]⟩
      · intro x
        obtain ⟨y,hy⟩ := hc.2.1 _ (az x)
        exact ⟨((pr A).f 1).fn y, by rw [← (pr A).comm_d, hy, ret]⟩
    · intro h h0 hs
      have sub (n x) : (C.C n).add x ((C.C n).neg ((p n).fn x)) = (r n).fn x := by
        calc
          _ = (C.C n).add ((C.C n).add ((r n).fn x) ((p n).fn x))
              ((C.C n).neg ((p n).fn x)) := by rw [bez]
          _ = _ := by rw [(C.C n).add_assoc, cancel, (C.C n).add_zero]
      refine ⟨⟨inc B, pr B, fun n => linComp ((inc A).f _) (linComp (h n) ((pr A).f n)),
        ret B, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
      · intro x
        simp only [linComp, ← (inc A).comm_d, h0]
        exact sub 0 x
      · intro n x
        simp only [linComp, ← (inc A).comm_d, (pr A).comm_d, ← ((inc A).f (n+1)).map_add, hs]
        exact sub _ x
      · intro n x
        simp only [linComp, cross, mz]
      · intro n x
        let y := (h n).fn (((pr A).f n).fn x)
        exact Subtype.ext ((congrArg (p (n+1)).fn y.property).symm.trans (pr0 _ y.val))
  · intro k _ g M x y m
    rw [← M.act_bracket, cancel]
  · intro k _ P Q H
    constructor
    · intro φ
      let F := fun n => {u : LinMap (P.C n) (Q.C n) //
        ∀ x, ∃ y, (Q.d n).fn y = u.fn ((P.d n).fn x)}
      let a := H.lift_aug (linComp φ P.aug)
      let init : F 0 := ⟨a.1, by
        let b := H.lift_d0 1 (linComp a.1 (P.d 0)) (by
          intro x
          simp only [linComp, a.2, P.aug_d, mz])
        exact fun x => ⟨b.1.fn x, b.2 x⟩⟩
      let next := fun (n : ℕ) (u : F n) =>
        (show Σ' v : F (n+1), ∀ x, (Q.d n).fn (v.val.fn x) = u.val.fn ((P.d n).fn x) from by
          let lift : ∀ j (g : LinMap (P.C (j+1)) (Q.C j)),
              (∀ x, ∃ y, (Q.d j).fn y = g.fn x) →
              (Σ' v : LinMap (P.C (j+1)) (Q.C (j+1)), ∀ x, (Q.d j).fn (v.fn x) = g.fn x) := by
            intro j g hg
            cases j with
            | zero => exact H.lift_d0 _ g (fun x => by obtain ⟨y,hy⟩ := hg x; rw [← hy, Q.aug_d])
            | succ j => exact H.lift_d_succ _ j g (fun x => by obtain ⟨y,hy⟩ := hg x; rw [← hy, Q.d_sq])
          let b := lift n (linComp u.val (P.d n)) u.property
          refine ⟨⟨b.1, ?_⟩, b.2⟩
          let c := H.lift_d_succ (n+2) n (linComp b.1 (P.d (n+1))) (by
            intro x
            simp only [linComp, b.2, P.d_sq, mz])
          exact fun x => ⟨c.1.fn x, c.2 x⟩)
      let f : ∀ n, F n := Nat.rec (motive := F) init (fun n u => (next n u).1)
      exact ⟨⟨fun n => (f n).val, fun n x => ((next n (f n)).2 x).symm,
        φ, fun x => (a.2 x).symm⟩, fun _ => rfl⟩
    · intro f g he
      let D := fun n => linSub (f.f n) (g.f n)
      have hd (n x) : (Q.d n).fn ((D (n+1)).fn x) = (D n).fn ((P.d n).fn x) := by
        simp only [D, linSub, (Q.d n).map_add, mn, f.comm_d, g.comm_d]
      let F := fun n => {u : LinMap (P.C n) (Q.C (n+1)) //
        ∀ x, (Q.d n).fn (u.fn ((P.d n).fn x)) = (D n).fn ((P.d n).fn x)}
      let a := H.lift_d0 0 (D 0) (by
        intro x
        simp only [D, linSub, Q.aug.map_add, mn, ← f.comm_aug, ← g.comm_aug, he, cancel])
      let init : F 0 := ⟨a.1, fun _ => a.2 _⟩
      let next := fun (n : ℕ) (u : F n) =>
        (show Σ' v : F (n+1), ∀ x, (Q.d (n+1)).fn (v.val.fn x) =
          (linSub (D (n+1)) (linComp u.val (P.d n))).fn x from by
          let b := H.lift_d_succ (n+1) n (linSub (D (n+1)) (linComp u.val (P.d n))) (by
            intro x
            change (Q.d n).fn ((Q.C _).add ((D _).fn x) ((Q.C _).neg (u.val.fn ((P.d n).fn x)))) = _
            rw [(Q.d n).map_add, mn, hd, u.property, cancel])
          refine ⟨⟨b.1, ?_⟩, b.2⟩
          intro x
          rw [b.2]
          simp only [linSub, linComp, P.d_sq, mz]
          have z := (Q.C (n+1)).neg_add_cancel (Q.C (n+1)).zero
          rw [(Q.C _).add_zero] at z
          rw [z, (Q.C _).add_zero])
      let s : ∀ n, F n := Nat.rec (motive := F) init (fun n u => (next n u).1)
      refine ⟨fun n => (s n).val, fun x => (a.2 x).symm, ?_⟩
      intro n x
      change (D (n+1)).fn x = (Q.C _).add ((Q.d (n+1)).fn ((next n (s n)).1.val.fn x)) _
      rw [(next n (s n)).2]
      simp only [linSub, linComp, (Q.C (n+1)).add_assoc, (Q.C (n+1)).neg_add_cancel,
        (Q.C (n+1)).add_zero]
  · intro k _ _
    let X := vec k (ℤ → k)
    refine ⟨alg k, trivialM k, std k, seqM k, std k, res k, res k, ac k X,
      scalarSplit (res k) (1+1+1), retract (res k), rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, exactRes k, exactRes k, acyclic k X, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => (1 : k), fun h => one_ne_zero (congrFun h 0)⟩
    · exact ⟨(0,1), (one_ne_zero : (1:k) ≠ 0)⟩
    · exact ⟨(0,1), fun h => (one_ne_zero : (1:k) ≠ 0) (congrArg Prod.fst h)⟩
    · intro n x
      simp only [retract, ident, linId, scalarSplit, linComp, onePoly]
    · refine ⟨(0,1,0), (1,0,0), (0,0,1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [alg, vec, Prod.ext_iff]; ring
      · simp [alg, vec, Prod.ext_iff]; ring
      · simp [alg, vec, Prod.ext_iff]
      · simp [std, vec, Prod.ext_iff]; intros; constructor <;> ring
      · simp only [seqM, vec]; intro v; funext i; simp; ring
      · simp [std, vec, Prod.ext_iff]; intros; constructor <;> ring
