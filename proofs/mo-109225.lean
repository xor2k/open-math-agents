import OMAStatements.S_mo_109225
import Mathlib

open OMA.S_mo_109225
namespace Dem
noncomputable section
variable {R : CRing} {n : ℕ}

local instance (R : CRing) : Add R.Carrier := ⟨R.add⟩
local instance (R : CRing) : Zero R.Carrier := ⟨R.zero⟩
local instance (R : CRing) : One R.Carrier := ⟨R.one⟩
local instance (R : CRing) : Neg R.Carrier := ⟨R.neg⟩
local instance (R : CRing) : Mul R.Carrier := ⟨R.mul⟩
local instance (R : CRing) : CommRing R.Carrier :=
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

abbrev G (n : ℕ) (R : CRing) := AddMonoidAlgebra R.Carrier (Weight n)
open AddMonoidAlgebra

abbrev H (n : ℕ) := Weight n →+ Weight n
def E (R : CRing) (a : Weight n) : G n R := single a 1
def C (n : ℕ) (q : R.Carrier) : G n R := single 0 q
def V (p : H n) : GroupRing n R → G n R
  | [] => 0
  | (a,c)::f => single (p a) c + V p f

lemma we (u v : Weight n) : weightEq u v = true ↔ u = v := by
  have aux (k : ℕ) (h : k ≤ n) : weightEq.go u v k h = true ↔
      ∀ j (hj : j < k), u ⟨j, by omega⟩ = v ⟨j, by omega⟩ := by
    induction k with
    | zero => simp [weightEq.go]
    | succ k ih =>
      rw [weightEq.go, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨a,b⟩ j hj
        by_cases e : j = k
        · subst j; exact a
        exact b j (by omega)
      · intro a
        exact ⟨a k (by omega), fun j hj => a j (by omega)⟩
  unfold weightEq
  rw [aux]
  exact ⟨fun h => funext fun ⟨j,hj⟩ => h j hj, by rintro rfl; simp⟩

abbrev I (n : ℕ) : H n := AddMonoidHom.id _
lemma vc (f : GroupRing n R) (u : Weight n) :
    (V (I n) f).coeff u = OMA.S_mo_109225.coeff f u := by
  classical
  induction f with
  | nil => rfl
  | cons a f ih =>
    obtain ⟨a,c⟩ := a
    simp only [V, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply,
      I, AddMonoidHom.id_apply, OMA.S_mo_109225.coeff, we] at *
    split <;> simp [ih, show R.add = (· + ·) from rfl]

lemma eqv {f g : GroupRing n R} : EqGR f g ↔ V (I n) f = V (I n) g := by
  unfold EqGR
  simp only [← vc]
  exact ⟨fun h => coeff_injective (Finsupp.ext h), fun h u => by rw [h]⟩

lemma reg (a : Weight n) (ha : a ≠ 0) {x y : G n R}
    (h : (1 - E R a) * x = (1 - E R a) * y) : x = y := by
  classical
  let z := x - y
  have hz : z = E R a * z := sub_eq_zero.mp (by
    have t : (1 - E R a) * z = 0 := by rw [show z = x-y from rfl, mul_sub,h,sub_self]
    simpa [sub_mul] using t)
  suffices z = 0 from sub_eq_zero.mp this
  by_contra hn
  obtain ⟨u,hu⟩ := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hn)
  have step (w : Weight n) : z.coeff (a+w) = z.coeff w := by
    conv => lhs; rw [hz]
    unfold E
    rw [coeff_single_mul_eq_mul_coeff w (by simp), one_mul]
  have mem (k : ℕ) : k • a + u ∈ z.coeff.support := by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [Finsupp.mem_support_iff, succ_nsmul', add_assoc, step]
      exact Finsupp.mem_support_iff.mp ih
  let F : ℕ → ↥z.coeff.support := fun k => ⟨_,mem k⟩
  obtain ⟨k,l,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite F
  have ee : k • a = l • a := add_right_cancel (congrArg Subtype.val e)
  apply ne
  by_contra neq
  apply ha
  funext j
  have t := congrFun ee j
  simp only [Pi.smul_apply, nsmul_eq_mul] at t
  exact (mul_eq_zero.mp (show ((k : ℤ) - l) * a j = 0 by rw [sub_mul,t,sub_self])).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast neq))

variable (p : H n) (q : R.Carrier) (f g : GroupRing n R)
lemma va : V p (addGR f g) = V p f + V p g := by
  unfold addGR
  induction f with
  | nil => simp [V]
  | cons a f ih => cases a; simp [V,ih,add_assoc]

lemma vs : V p (smulGR q f) = C n q * V p f := by
  unfold smulGR
  induction f with
  | nil => simp [V]
  | cons a f ih => cases a; simp [V,mul_add,C,single_mul_single]; rw [ih]; rfl

lemma vn : V p (negGR f) = -V p f := by
  unfold negGR
  induction f with
  | nil => simp [V]
  | cons a f ih => cases a; simp [V,add_comm,show R.neg = Neg.neg from rfl] at ih ⊢; rw [ih,add_comm]

lemma vm : V p (mulGR f g) = V p f * V p g := by
  unfold mulGR
  induction f with
  | nil => simp [V]
  | cons a f ih =>
    obtain ⟨a,c⟩ := a
    rw [List.flatMap_cons, ← addGR, va, ih, V, add_mul]
    congr 1
    clear ih
    induction g with
    | nil => simp [V]
    | cons b g ig =>
      cases b
      simp [V,mul_add,single_mul_single,show R.mul = (· * ·) from rfl,
        show @weightAdd n = (· + ·) from rfl] at ig ⊢
      exact ig

lemma ee (a b : Weight n) : E R (a+b) = E R a * E R b := by
  simp [E,single_mul_single]
lemma ez : E R (0 : Weight n) = 1 := by simp [E,one_def]
lemma ce : C n (R.add R.one (R.neg q)) = 1 - C n q := by
  change single 0 (1 + -q) = _
  rw [single_add,single_neg,sub_eq_add_neg,one_def]; rfl

lemma geo (a b : Weight n) (m : ℕ) :
    (1 - E R (p b)) * V p (geomSum a b q m) =
    single (p a) q - single (p (a + m • b)) q := by
  induction m generalizing a with
  | zero => simp [geomSum,V]
  | succ m ih =>
    rw [geomSum,V,mul_add,ih,sub_mul,one_mul,E,single_mul_single,one_mul]
    change single (p a) q - single (p b + p a) q +
      (single (p (a+b)) q - single (p (a+b+m • b)) q) = _
    rw [succ_nsmul',← add_assoc,map_add p a b,add_comm (p b)]
    abel

structure Idx (n : ℕ) where
  i : ℕ
  h : i + 1 < n
variable (r s : Idx n)
def A := -simpleRoot r.i r.h
def S : H n where
  toFun := simpleRefl r.i r.h
  map_zero' := by ext; simp [simpleRefl]
  map_add' := by intro u v; ext; simp [simpleRefl]; split_ifs <;> rfl
abbrev D := @demazure n R r.i r.h
abbrev T := @qDemazure n R q r.i r.h
abbrev B := @reflGR n R r.i r.h

lemma vb : V p (B r f) = V (p.comp (S r)) f := by
  unfold B reflGR
  induction f with
  | nil => rfl
  | cons a f ih => cases a; rw [List.map_cons,V,V,ih]; rfl

lemma shift (w : Weight n) :
    S r w = w + (w ⟨r.i,Nat.lt_of_succ_lt r.h⟩ - w ⟨r.i+1,r.h⟩) • A r := by
  ext k
  simp [S,simpleRefl,A,simpleRoot]
  split_ifs with h h'
  · have e : k = ⟨r.i,Nat.lt_of_succ_lt r.h⟩ := Fin.ext h
    rw [e]; simp
  · have e : k = ⟨r.i+1,r.h⟩ := Fin.ext h'
    rw [e]; simp
  · simp

lemma base (w : Weight n) :
    (1 - E R (p (A r))) * V p (demazureBasis r.i r.h w) =
    E R (p w) - E R (p (A r)) * E R (p (S r w)) := by
  let k := w ⟨r.i,Nat.lt_of_succ_lt r.h⟩ - w ⟨r.i+1,r.h⟩
  rw [← ee,← map_add,shift]
  change _ = _ - E R (p (A r + (w + k • A r)))
  unfold demazureBasis
  dsimp only
  split
  · change _ * V p (geomSum w (A r) (1 : R.Carrier) (k.toNat+1)) = _
    rw [geo]
    have e : ((k.toNat+1 : ℕ) : ℤ) = k+1 := by omega
    change single (p w) (1 : R.Carrier) - single (p (w + (k.toNat+1) • A r)) 1 = _
    rw [← natCast_zsmul _ (k.toNat+1),e,add_smul,one_smul,
      add_comm (k • A r),add_left_comm]
    rfl
  · split
    · have e : k = -1 := by omega
      simp [V,e]
    · let b := simpleRoot r.i r.h
      let m := (-k-1).toNat
      have e : (m : ℤ) = -k-1 := by unfold m; omega
      have en : A r + b = 0 := neg_add_cancel _
      have t : A r + (w+b+m • b) = A r + (w+k • A r) := by
        rw [← natCast_zsmul b m,e,sub_smul,one_smul,neg_smul]
        change _ = _ + (w + k • (-b))
        rw [smul_neg]; abel
      have u : E R (p (A r)) * E R (p b) = 1 := by rw [← ee,← map_add,en,map_zero,ez]
      rw [show 1 - E R (p (A r)) = -E R (p (A r)) * (1 - E R (p b)) by
            rw [mul_sub,mul_one,neg_mul,u]; ring, mul_assoc]
      change -E R (p (A r)) * ((1 - E R (p b)) *
        V p (geomSum (w+b) b (-(1 : R.Carrier)) m)) = _
      rw [geo,single_neg,single_neg]
      change -E R (p (A r)) * (-E R (p (w+b)) - -E R (p (w+b+m • b))) = _
      rw [neg_mul,mul_sub,mul_neg,mul_neg,← ee,← ee,← map_add,← map_add,t,
        add_left_comm (A r) w,en,add_zero]
      ring

lemma vd : (1 - E R (p (A r))) * V p (D r f) =
    V p f - E R (p (A r)) * V (p.comp (S r)) f := by
  unfold D demazure
  induction f with
  | nil => simp [V]
  | cons a f ih =>
    obtain ⟨w,c⟩ := a
    rw [List.flatMap_cons,← addGR,va,mul_add,ih,vs,mul_left_comm,base,V,V]
    have aux (u : Weight n) : single u c = C n c * E R u := by
      simp [C,E,single_mul_single]
    rw [aux,aux,AddMonoidHom.comp_apply]
    ring

lemma vt : V p (T q r f) =
    (1-C n q)*V p (D r f) + C n q * V (p.comp (S r)) f := by
  unfold T qDemazure
  rw [va,vs,vs,ce,vb]

def Law (Q : G n R) (L : Idx n → GroupRing n R → GroupRing n R) :=
  ∀ (r : Idx n) (p : H n) (f : GroupRing n R),
  (1-E R (p (A r))) * V p (L r f) =
    (1-Q)*V p f + (Q-E R (p (A r))) * V (p.comp (S r)) f

lemma dl : Law (0 : G n R) D := by
  intro r p f
  rw [vd]; ring
lemma tl : Law (C n q) (T q) := by
  intro r p f
  rw [vt,mul_add,mul_left_comm,vd]; ring

lemma nz : A r ≠ 0 := by
  intro h
  have t := congrFun h ⟨r.i,Nat.lt_of_succ_lt r.h⟩
  simp [A,simpleRoot] at t

lemma inv : (S r).comp (S r) = I n := by
  ext w k
  simp [I,S,simpleRefl]
  split_ifs with h h'
  · rw [show k = ⟨r.i,Nat.lt_of_succ_lt r.h⟩ from Fin.ext h]
  · rw [show k = ⟨r.i+1,r.h⟩ from Fin.ext h']
  · rfl

lemma flipA : S r (A r) = -A r := by
  ext k
  simp [S,A,simpleRefl,simpleRoot]
  split_ifs <;> simp_all

variable {Q : G n R} {L : Idx n → GroupRing n R → GroupRing n R}
lemma rev (h : Law Q L) :
    (1-E R (A r))*V (S r) (L r f) =
    -E R (A r)*(1-Q)*V (S r) f + (1-Q*E R (A r))*V (I n) f := by
  have t := h r (S r) f
  rw [inv,flipA] at t
  have e : E R (A r) * E R (-A r) = 1 := by rw [← ee,add_neg_cancel,ez]
  linear_combination -E R (A r) * t + (V (I n) f - V (S r) (L r f)) * e

lemma plain (h : Law Q L) :
    (1-E R (A r))*V (I n) (L r f) =
    (1-Q)*V (I n) f + (Q-E R (A r))*V (S r) f := h r (I n) f

lemma stable : V (S r) (D r f) = V (I n) (D r f) := by
  apply reg _ (nz r)
  rw [rev f r dl,plain f r dl]; ring

lemma fixed (h : Law Q L) (hf : V (S r) f = V (I n) f) :
    V (I n) (L r f) = V (I n) f := by
  apply reg _ (nz r)
  rw [plain f r h,hf]; ring

lemma quad (h : Law Q L) :
    V (I n) (L r (L r f)) = (1-Q)*V (I n) (L r f) + Q*V (I n) f := by
  apply reg _ (nz r)
  rw [plain _ r h,mul_add,mul_left_comm (1-E R (A r)) (1-Q)]
  apply reg _ (nz r)
  linear_combination (Q-E R (A r)) * rev f r h +
    (1-Q)*E R (A r) * plain f r h

lemma farS (d : r.i + 2 ≤ s.i) : (S r).comp (S s) = (S s).comp (S r) := by
  ext w k
  simp only [AddMonoidHom.comp_apply,S,AddMonoidHom.coe_mk,ZeroHom.coe_mk,simpleRefl]
  split_ifs <;> first | rfl | omega

lemma farA (d : r.i + 2 ≤ s.i) : S r (A s) = A s ∧ S s (A r) = A r := by
  constructor <;> ext k <;> simp [S,A,simpleRoot,simpleRefl] <;>
    split_ifs <;> first | rfl | omega

lemma far (d : r.i + 2 ≤ s.i) (h : Law Q L) :
    V (I n) (L r (L s f)) = V (I n) (L s (L r f)) := by
  obtain ⟨a,b⟩ := farA r s d
  have t := h s (S r) f
  have u := h r (S s) f
  rw [a,farS r s d] at t
  rw [b] at u
  apply reg _ (nz r)
  apply reg _ (nz s)
  rw [plain _ r h, mul_left_comm (1-E R (A s)) _ (V _ (L s (L r f))),plain _ s h]
  linear_combination (1-Q) * plain f s h + (Q-E R (A r))*t -
    (1-Q)*plain f r h - (Q-E R (A s))*u

lemma adjS (d : s.i = r.i + 1) :
    ((S r).comp (S s)).comp (S r) = ((S s).comp (S r)).comp (S s) := by
  ext w k
  simp [S,simpleRefl,show r.i ≠ s.i by omega, show s.i ≠ r.i by omega,
    show r.i+1 = s.i by omega,show s.i+1 ≠ r.i by omega,show r.i ≠ s.i+1 by omega]
  split_ifs <;> first | rfl | omega

lemma adjA (d : s.i = r.i + 1) :
    S r (A s) = A r + A s ∧ S s (A r) = A s + A r := by
  constructor <;> ext k <;> simp [S,A,simpleRoot,simpleRefl] <;>
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma poly {M : Type} [CommRing M]
    (x y q f a b c d w i j k l m o u v p t U W z Z : M)
    (hi : (1-x)*i = (1-q)*f+(q-x)*a)
    (hj : (1-y)*j = (1-q)*f+(q-y)*b)
    (hk : (1-x*y)*k = (1-q)*b+(q-x*y)*c)
    (hl : (1-x*y)*l = (1-q)*a+(q-x*y)*d)
    (hm : (1-y)*m = (1-q)*d+(q-y)*w)
    (ho : (1-x)*o = (1-q)*c+(q-x)*w)
    (hu : (1-y)*u = (1-q)*i+(q-y)*k)
    (hv : (1-x*y)*v = (1-q)*p+(q-x*y)*m)
    (hp : (1-x)*p = -x*(1-q)*a+(1-q*x)*f)
    (ht : (1-y)*t = -y*(1-q)*b+(1-q*y)*f)
    (hz : (1-x)*z = (1-q)*u+(q-x)*v)
    (hU : (1-x)*U = (1-q)*j+(q-x)*l)
    (hW : (1-x*y)*W = (1-q)*t+(q-x*y)*o)
    (hZ : (1-y)*Z = (1-q)*U + (q-y)*W) :
    (1-x)*((1-y)*((1-x)*((1-y)*((1-x*y)*z)))) =
    (1-x)*((1-y)*((1-x)*((1-y)*((1-x*y)*Z)))) := by
  linear_combination
    (1-y)*((1-x)*(1-y)*(1-x*y)*hz +
      (1-q)*((1-x)*(1-x*y)*hu+(1-q)*(1-x*y)*hi+(q-y)*(1-x)*hk) +
      (q-x)*((1-x)*(1-y)*hv+(1-q)*(1-y)*hp+(q-x*y)*(1-x)*hm)) -
    (1-x)*((1-y)*(1-x)*(1-x*y)*hZ +
      (1-q)*((1-y)*(1-x*y)*hU+(1-q)*(1-x*y)*hj+(q-x)*(1-y)*hl) +
      (q-y)*((1-y)*(1-x)*hW+(1-q)*(1-x)*ht+(q-x*y)*(1-y)*ho))

lemma braid (d : s.i = r.i + 1) (h : Law Q L) :
    V (I n) (L r (L s (L r f))) = V (I n) (L s (L r (L s f))) := by
  obtain ⟨a,b⟩ := adjA r s d
  rw [add_comm] at b
  have na : A r + A s ≠ 0 := by
    rw [← a]
    intro e
    apply nz s
    have j := congrArg (S r) e
    rw [map_zero] at j
    exact (DFunLike.congr_fun (inv r) (A s)).symm.trans j
  have k := h r (S s) f
  have l := h s (S r) f
  have m := h r ((S r).comp (S s)) f
  have o := h s ((S s).comp (S r)) f
  have v := h s (S r) (L r f)
  have W := h r (S s) (L s f)
  rw [b,ee] at k W
  rw [a,ee] at l v
  rw [AddMonoidHom.comp_apply,b,map_add,flipA,a,neg_add_cancel_left,adjS r s d] at m
  rw [AddMonoidHom.comp_apply,a,map_add,b,flipA,add_neg_cancel_right] at o
  apply reg _ na
  rw [ee]
  apply reg _ (nz s)
  apply reg _ (nz r)
  apply reg _ (nz s)
  apply reg _ (nz r)
  exact poly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (plain f r h) (plain f s h) k l m o (plain _ s h) v
    (rev f r h) (rev f s h) (plain _ r h) (plain _ r h) W (plain _ s h)

lemma numerator :
    EqGR (mulGR (oneMinusExpNegAlpha r.i r.h) (D r f))
      (addGR f (negGR (mulGR (basisExp (A r)) (B r f)))) := by
  rw [eqv,vm,oneMinusExpNegAlpha,va,vn,va,vn,vm,vb]
  have e (w : Weight n) : V (I n) (basisExp (R := R) w) = E R w := by
    unfold basisExp monomial
    rw [V,V,add_zero]; rfl
  rw [e,e,e]
  change (E R 0 + -E R (A r)) * _ = _
  rw [ez,← sub_eq_add_neg,← sub_eq_add_neg]
  exact vd (I n) f r

lemma nq :
    EqGR (mulGR (oneMinusExpNegAlpha r.i r.h) (T q r f))
      (addGR (smulGR (R.add R.one (R.neg q)) f)
        (mulGR (qMinusExpNegAlpha q r.i r.h) (B r f))) := by
  rw [eqv,vm,oneMinusExpNegAlpha,va,vn,va,vs,ce,vm,qMinusExpNegAlpha,va,vn,vb]
  simp only [basisExp,monomial,V,add_zero]
  change (E R 0 + -E R (A r)) * _ = _ + (C n q + -E R (A r)) * _
  rw [ez,← sub_eq_add_neg,← sub_eq_add_neg]
  exact plain f r (tl q)

lemma spec :
    EqGR (T R.zero r f) (D r f) ∧ EqGR (T R.one r f) (B r f) := by
  have z : C n R.zero = 0 := single_zero _
  have o : C n R.one = 1 := by rw [one_def]; rfl
  rw [eqv,eqv,vt,vt,vb,z,o]
  simp

lemma classicalLaws :
    EqGR (B r (D r f)) (D r f) ∧
    EqGR (D r (D r f)) (D r f) ∧
    EqGR (D r (B r f)) (addGR (addGR f (B r f)) (negGR (D r f))) ∧
    (EqGR (B r f) f → EqGR (D r f) f ∧ EqGR (T q r f) f) := by
  simp only [eqv,va,vn,vb]
  refine ⟨stable f r, fixed _ r dl (stable f r), ?_, fun h =>
    ⟨fixed f r dl h, fixed f r (tl q) h⟩⟩
  apply reg _ (nz r)
  rw [plain _ r dl,vb,vb,inv]
  change (1-0 : G n R)*V (S r) f + _ = _
  linear_combination plain f r dl

lemma quadratic :
    EqGR (T q r (T q r f))
      (addGR (smulGR (R.add R.one (R.neg q)) (T q r f)) (smulGR q f)) := by
  rw [eqv,va,vs,vs,ce]
  exact quad f r (tl q)

lemma last (d : s.i = r.i + 1) :
    EqGR (D r (D s (D r f))) (D s (D r (D s f))) ∧
    EqGR (T q r (T q s (T q r f))) (T q s (T q r (T q s f))) ∧
    EqGR (B r (D r (D s (D r f)))) (D r (D s (D r f))) ∧
    EqGR (B s (D r (D s (D r f)))) (D r (D s (D r f))) := by
  simp only [eqv,vb]
  have e := braid f r s d dl
  refine ⟨e,braid f r s d (tl q),stable _ r,?_⟩
  have cv (g : GroupRing n R) (u : Weight n) :
      (V (S s) g).coeff u = (V (I n) g).coeff (S s u) := by
    classical
    have invol (w : Weight n) : S s (S s w) = w := DFunLike.congr_fun (inv s) w
    have iffS (w : Weight n) : S s w = u ↔ w = S s u :=
      ⟨fun h => by rw [← h,invol],fun h => by rw [h,invol]⟩
    induction g with
    | nil => rfl
    | cons a g ih =>
      cases a
      simp only [V,coeff_add,Finsupp.add_apply,coeff_single,Finsupp.single_apply,
        ih,iffS,I,AddMonoidHom.id_apply] at *
  have transfer {g u : GroupRing n R} (he : V (I n) g = V (I n) u) :
      V (S s) g = V (S s) u := by
    apply coeff_injective
    ext w
    rw [cv,cv,he]
  exact (transfer e).trans ((stable _ s).trans e.symm)

end
end Dem

open Dem in
theorem OMA.solution : type_of% @OMA.S_mo_109225.main := by
  intro R q n
  exact ⟨fun i hi f => numerator f ⟨i,hi⟩,
    fun i hi f => nq q f ⟨i,hi⟩,
    fun i hi f => spec f ⟨i,hi⟩,
    fun i hi f => classicalLaws q f ⟨i,hi⟩,
    fun i hi f => quadratic q f ⟨i,hi⟩,
    fun i j hi hj d f =>
      ⟨eqv.mpr (far f ⟨i,hi⟩ ⟨j,hj⟩ d dl),eqv.mpr (far f ⟨i,hi⟩ ⟨j,hj⟩ d (tl q))⟩,
    fun i hi f => last q f ⟨i,Nat.lt_of_succ_lt hi⟩ ⟨i+1,hi⟩ rfl⟩
