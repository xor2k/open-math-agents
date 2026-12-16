import OMAStatements.S_mo_463204
import Mathlib

open OMA.S_mo_463204

namespace Witness

structure V where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
deriving DecidableEq

def z : V := ⟨false,false,false,false,false⟩
def plus (x y : V) : V :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e⟩

def prod (t : Bool) (x y : V) : V :=
  if t then
    ⟨false,false,x.a*y.a,x.a*y.b+x.b*y.a,x.b*y.b⟩
  else
    ⟨false,x.a*y.a,x.a*y.b+x.b*y.a,
      x.a*y.c+x.b*y.b+x.c*y.a,
      x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

def sq (t : Bool) (k : Nat) (x : V) : V :=
  if k = 0 then x
  else if t then
    match k with
    | 1 => ⟨false,x.a,false,false,x.d⟩
    | 2 => ⟨false,false,x.a,x.b,x.c⟩
    | 3 => ⟨false,false,false,false,x.b⟩
    | _ => z
  else
    match k with
    | 3 => ⟨false,x.a,false,x.c,false⟩
    | 6 => ⟨false,false,false,x.b,x.c⟩
    | _ => z

def basis (i : Fin 5) : V :=
  ⟨i == 0, i == 1, i == 2, i == 3, i == 4⟩

def deg (t : Bool) (i : Fin 5) : Nat :=
  if t then i.val + 2 else 3 * (i.val + 1)

def homogeneous (t : Bool) (n : Nat) (x : V) : Prop :=
  x = z ∨ ∃ i, n = deg t i ∧ x = basis i

instance (t n x) : Decidable (homogeneous t n x) := by
  unfold homogeneous
  infer_instance

lemma pa (x y w : V) : plus (plus x y) w = plus x (plus y w) := by
  simp [plus, add_assoc]

lemma pc (x y : V) : plus x y = plus y x := by simp [plus, add_comm]
lemma pz (x : V) : plus z x = x := by simp [plus,z,show false = (0 : Bool) by rfl]
lemma pp (x : V) : plus x x = z := by
  have h (b : Bool) : b + b = false := by cases b <;> rfl
  simp [plus,z,h]

lemma ma (t : Bool) (x y w : V) :
    prod t (prod t x y) w = prod t x (prod t y w) := by
  cases t <;> simp [prod,show false = (0 : Bool) by rfl]
  and_intros <;> ring

lemma mc (t : Bool) (x y : V) : prod t x y = prod t y x := by
  cases t <;> simp [prod] <;> and_intros <;> ring

lemma md (t : Bool) (x y w : V) :
    prod t x (plus y w) = plus (prod t x y) (prod t x w) := by
  cases t <;> simp [prod,plus,show false = (0 : Bool) by rfl] <;> and_intros <;> ring

lemma mz (t : Bool) (x : V) : prod t x z = z := by
  cases t <;> simp [prod,z,show false = (0 : Bool) by rfl]

lemma large (t : Bool) (k : Nat) (h : 6 < k) (x : V) : sq t k x = z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  cases t <;> rfl

lemma sz (t : Bool) (k : Nat) : sq t k z = z := by
  by_cases h : 6 < k
  · exact large t k h z
  have hk : k ≤ 6 := by omega
  cases t <;> interval_cases k <;> rfl

lemma sp (t : Bool) (k : Nat) (x y : V) :
    sq t k (plus x y) = plus (sq t k x) (sq t k y) := by
  by_cases h : 6 < k
  · simp only [large t k h,pp]
  have hk : k ≤ 6 := by omega
  cases t <;> interval_cases k <;> rfl

set_option maxHeartbeats 4000000 in
lemma table : ∀ (t : Bool) (i j : Fin 5) (k : Fin 13),
    sq t k (prod t (basis i) (basis j)) =
      f2Sum z plus (k.val + 1) (fun a =>
        prod t (sq t a (basis i)) (sq t (k.val - a) (basis j))) := by
  decide +kernel

lemma mt : ∀ (t : Bool) (i j : Fin 5),
    homogeneous t (deg t i + deg t j) (prod t (basis i) (basis j)) := by
  decide +kernel

lemma st : ∀ (t : Bool) (i : Fin 5) (k : Fin 7),
    homogeneous t (deg t i + k.val) (sq t k (basis i)) ∧
    (deg t i < k.val → sq t k (basis i) = z) := by
  decide +kernel

lemma top : ∀ (t : Bool) (i : Fin 5),
    sq t (deg t i) (basis i) = prod t (basis i) (basis i) := by
  decide +kernel

lemma inj : ∀ (t : Bool) (i j : Fin 5), deg t i = deg t j → i = j := by
  decide +kernel

lemma sumZ (n : Nat) (f : Nat → V) (h : ∀ a, f a = z) :
    f2Sum z plus n f = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [f2Sum, ih, h, pz]

def alg (t : Bool) : GradedF2SteenrodAlg where
  Carrier := V
  zero := z
  add := plus
  mul := prod t
  add_assoc := pa
  add_comm := pc
  zero_add := pz
  add_self := pp
  mul_assoc := ma t
  mul_comm := mc t
  left_distrib := md t
  mul_zero := mz t
  InDeg := homogeneous t
  zero_inDeg _ := Or.inl rfl
  add_inDeg := by
    intro d x y hx hy
    rcases hx with rfl | ⟨i,rfl,rfl⟩
    · rwa [pz]
    rcases hy with rfl | ⟨j,h,rfl⟩
    · rw [pc,pz]
      exact Or.inr ⟨i,rfl,rfl⟩
    rw [inj t i j h,pp]
    exact Or.inl rfl
  mul_inDeg := by
    intro i j x y hx hy
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · exact Or.inl ((mc t z y).trans (mz t y))
    rcases hy with rfl | ⟨b,rfl,rfl⟩
    · exact Or.inl (mz t _)
    exact mt t a b
  Sq := sq t
  Sq_inDeg := by
    intro i k x hx
    by_cases h : 6 < k
    · exact Or.inl (large t k h x)
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · exact Or.inl (sz t k)
    exact (st t a ⟨k,by omega⟩).1
  Sq_zero _ := rfl
  Sq_add := sp t
  Sq_top := by
    intro i x hx
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · rw [sz,mz]
    exact top t a
  Sq_gt := by
    intro i k x hx hik
    by_cases h : 6 < k
    · exact large t k h x
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · exact sz t k
    exact (st t a ⟨k,by omega⟩).2 hik
  Sq_mul := by
    intro i j k x y hx hy
    by_cases h : 12 < k
    · rw [large t k (by omega)]
      symm
      apply sumZ
      intro a
      by_cases ha : 6 < a
      · rw [large t a ha,mc,mz]
      rw [large t (k-a) (by omega),mz]
    rcases hx with rfl | ⟨a,rfl,rfl⟩
    · rw [mc,mz,sz]
      symm
      apply sumZ
      intro a
      rw [sz,mc,mz]
    rcases hy with rfl | ⟨b,rfl,rfl⟩
    · rw [mz,sz]
      symm
      apply sumZ
      intro a
      rw [sz,mz]
    exact table t a b ⟨k,by omega⟩

def wu : WuThomMSO3 (alg true) where
  U := basis 1
  w2 := basis 0
  w3 := basis 1
  U_deg := Or.inr ⟨1,rfl,rfl⟩
  w2_deg := Or.inr ⟨0,rfl,rfl⟩
  w3_deg := Or.inr ⟨1,rfl,rfl⟩
  Sq1_U := rfl
  Sq2_U := rfl
  Sq3_U := rfl
  Sq1_w2 := rfl

def grp : AbGrp where
  Carrier := Bool
  zero := false
  add := (· + ·)
  neg := id
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := by decide

def red : Mod2Reduction grp (alg false) 3 where
  red2 b := Bool.rec z (basis 0) b
  map_zero := rfl
  map_add := by intro x y; cases x <;> cases y <;> rfl
  map_neg _ := rfl
  map_deg := by
    intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inr ⟨0,rfl,rfl⟩

end Witness

namespace Computation

lemma vanish (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A) :
    A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U ∧
    thomObstruction A W.U = A.zero := by
  let : Std.Associative A.mul := ⟨A.mul_assoc⟩
  let : Std.Commutative A.mul := ⟨A.mul_comm⟩
  have zm (x) : A.mul A.zero x = A.zero := by rw [A.mul_comm,A.mul_zero]
  have az (x) : A.add x A.zero = x := by rw [A.add_comm,A.zero_add]
  have rd (x y w) : A.mul (A.add x y) w = A.add (A.mul x w) (A.mul y w) := by
    rw [A.mul_comm,A.left_distrib,A.mul_comm w x,A.mul_comm w y]
  have h : A.Sq 4 (A.Sq 2 W.U) =
      A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U := by
    rw [W.Sq2_U,A.Sq_mul W.w2_deg W.U_deg]
    simp only [f2Sum, Nat.reduceSub, A.Sq_zero, A.Sq_gt W.U_deg (show 3 < 4 by decide),
      A.Sq_gt W.w2_deg (show 2 < 3 by decide), A.Sq_gt W.w2_deg (show 2 < 4 by decide),
      A.Sq_top W.w2_deg,W.Sq1_w2,W.Sq3_U,W.Sq2_U,W.Sq1_U,A.mul_zero,
      zm,A.zero_add,az,powA,rd]
    rw [A.add_comm]
    congr 1 <;> ac_rfl
  refine ⟨h,?_⟩
  have u : A.mul W.w3 W.U = A.mul W.U W.U :=
    W.Sq3_U.symm.trans (A.Sq_top W.U_deg)
  unfold thomObstruction
  rw [h,W.Sq2_U,rd,A.left_distrib]
  simp only [powA]
  have e : A.mul (A.mul W.U W.U) (A.mul (A.mul W.w3 W.w3) W.U) =
      A.mul (A.mul (A.mul (A.mul W.U W.U) W.U) W.U) W.U := by
    calc
      _ = A.mul (A.mul W.w3 W.U) (A.mul (A.mul W.w3 W.U) W.U) := by ac_rfl
      _ = _ := by rw [u]; ac_rfl
  rw [e,A.add_comm (A.mul (A.mul W.U W.U) _) _,← A.add_assoc,A.add_self,A.zero_add]
  convert A.add_self (A.mul (A.mul W.w2 W.U) (A.mul (A.mul W.w2 W.U) (A.mul W.w2 W.U))) using 2 <;> ac_rfl

lemma parity (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3)
    (c : G.Carrier) (ν : Int) :
    (ν % 2 ≠ 0 →
      R.red2 (zsmul G ν c) = R.red2 c ∧
      thomObstruction A (R.red2 (zsmul G ν c)) = thomObstruction A (R.red2 c)) ∧
    (ν % 2 = 0 →
      R.red2 (zsmul G ν c) = A.zero ∧
      thomObstruction A (R.red2 (zsmul G ν c)) = A.zero) := by
  have hn (n : Nat) : R.red2 (nsmul G n c) = if n % 2 = 0 then A.zero else R.red2 c := by
    induction n with
    | zero => exact R.map_zero
    | succ n ih =>
      rw [nsmul,R.map_add,ih]
      split <;> split <;> first | omega | apply A.zero_add | apply A.add_self
  have hi : R.red2 (zsmul G ν c) = if ν % 2 = 0 then A.zero else R.red2 c := by
    cases ν with
    | ofNat n =>
      rw [zsmul,hn]
      change _ = if (n : Int) % 2 = 0 then A.zero else R.red2 c
      split <;> split <;> first | rfl | omega
    | negSucc n => rw [zsmul,R.map_neg,hn]; split <;> split <;> first | rfl | omega
  constructor
  · intro h
    rw [hi,if_neg h]
    exact ⟨rfl,rfl⟩
  · intro h
    rw [hi,if_pos h]
    refine ⟨rfl,?_⟩
    have hs : A.Sq 2 A.zero = A.zero := by
      simpa only [A.add_self] using A.Sq_add 2 A.zero A.zero
    have hz (x) : A.mul A.zero x = A.zero := by rw [A.mul_comm,A.mul_zero]
    simp only [thomObstruction,powA,hs,hz,A.zero_add]

lemma obstruct (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3)
    (c : G.Carrier) (h : thomObstruction A (R.red2 c) ≠ A.zero)
    (ν : Int) (ho : ν % 2 ≠ 0) : ¬ AdmitsCodim3Lift G A R (zsmul G ν c) := by
  rintro ⟨M,W,f,hf⟩
  apply h
  rw [← ((parity G A R c ν).1 ho).1,← hf]
  have he := congrArg f.toFun (vanish M W).2
  simpa only [thomObstruction,powA,f.map_zero,f.map_add,f.map_mul,f.map_Sq] using he

end Computation

open Witness Computation

theorem OMA.solution : type_of% @OMA.S_mo_463204.main := by
  refine ⟨vanish, parity, obstruct, ?_, ?_⟩
  · have hn : thomObstruction (alg false) (red.red2 true) ≠ (alg false).zero := by
      change basis 4 ≠ z
      decide
    exact ⟨grp,alg false,red,true,Or.inr ⟨4,rfl,rfl⟩,hn,obstruct _ _ red true hn⟩
  · refine ⟨alg true,wu,?_,?_,?_,(vanish _ wu).2⟩
    · change basis 1 ≠ z
      decide
    · change basis 3 ≠ z
      decide
    · change basis 4 ≠ z
      decide
