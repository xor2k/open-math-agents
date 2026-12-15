import OMAStatements.S_mo_25407
import Mathlib

open OMA.S_mo_25407
namespace NodeProof
variable {R : CommRingData} {n : ℕ}

scoped instance z (S : CommRingData) : Zero S.Carrier := ⟨S.zero⟩
scoped instance ad (S : CommRingData) : Add S.Carrier := ⟨S.add⟩
scoped instance ng (S : CommRingData) : Neg S.Carrier := ⟨S.neg⟩
lemma mz (S : CommRingData) (x : S.Carrier) : S.mul x S.zero = S.zero := by
  have h := S.mul_add x S.zero S.zero
  rw [S.zero_add] at h
  have e := congrArg (fun t => S.add t (S.neg (S.mul x S.zero))) h
  change S.add (S.mul x S.zero) _ = S.add (S.add _ _) _ at e
  rw [S.add_assoc, S.add_neg, S.add_comm _ S.zero, S.zero_add] at e
  exact e.symm

scoped instance inst (S : CommRingData) : CommRing S.Carrier where
  zero := S.zero
  one := S.one
  add := S.add
  neg := S.neg
  mul := S.mul
  add_assoc := S.add_assoc
  add_comm := S.add_comm
  zero_add := S.zero_add
  add_zero a := (S.add_comm _ _).trans (S.zero_add a)
  neg_add_cancel a := (S.add_comm _ _).trans (S.add_neg a)
  mul_assoc := S.mul_assoc
  mul_comm := S.mul_comm
  one_mul := S.one_mul
  mul_one a := (S.mul_comm _ _).trans (S.one_mul a)
  left_distrib := S.mul_add
  right_distrib a b c := by
    change S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c)
    rw [S.mul_comm, S.mul_add, S.mul_comm c a, S.mul_comm c b]
  mul_zero := mz S
  zero_mul a := (S.mul_comm _ _).trans (mz S a)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma fs (f : Fin n → R.Carrier) : finSumR R n f = ∑ i, f i := by
  suffices ∀ (k : ℕ) (h : k ≤ n), finSumR.go R n f k h =
      ∑ i : Fin k, f (Fin.castLE h i) from this n le_rfl
  intro k
  induction k with
  | zero => intro h; simp [finSumR.go]; rfl
  | succ k ih => intro h; rw [finSumR.go, ih, Fin.sum_univ_castSucc]; rfl

def M (A : Mat R n) : Matrix (Fin n) (Fin n) R.Carrier := Matrix.of A
lemma mm (A B : Mat R n) : M (matMul R n A B) = M A * M B := by
  ext i j
  exact fs _
lemma mo : M (matOne R n) = 1 := by ext i j; simp [M, matOne, Matrix.one_apply]; rfl
lemma mi {A B : Mat R n} (h : M A = M B) : A = B := h

lemma zo (A : Mat R n) : matMul R n (matZero R n) A = matZero R n := by
  apply mi
  rw [mm]
  exact zero_mul (M A)
lemma oz (A : Mat R n) : matMul R n A (matZero R n) = matZero R n := by
  apply mi
  rw [mm]
  exact mul_zero (M A)
lemma io (A : Mat R n) : matMul R n (matOne R n) A = A := by
  apply mi
  rw [mm, mo, one_mul]
lemma oi (A : Mat R n) : matMul R n A (matOne R n) = A := by
  apply mi
  rw [mm, mo, mul_one]
lemma za (A : Mat R n) : matAdd R n (matZero R n) A = A := by
  funext i j; exact R.zero_add _
lemma az (A : Mat R n) : matAdd R n A (matZero R n) = A := by
  funext i j; exact add_zero (A i j)
lemma twice {A : Mat R n} (h : matAdd R n A A = A) : A = matZero R n := by
  funext i j
  exact add_left_cancel (a := A i j) ((congrFun (congrFun h i) j).trans (add_zero _).symm)

variable {A B C D : Mat R n} {Q : BlockMat4 R n}

lemma entry {X Y : BlockMat4 R n} (h : X = Y) (i j : Fin 4) : X i j = Y i j :=
  congrFun (congrFun h i) j

lemma wu (A : Mat R n) (i j : Fin 4) : wildU R n A i j =
    if i = 1 ∧ j = 0 then matOne R n else if i = 3 ∧ j = 1 then A else
    if i = 3 ∧ j = 2 then matOne R n else matZero R n := by
  fin_cases i <;> fin_cases j <;> rfl
lemma wv (B : Mat R n) (i j : Fin 4) : wildV R n B i j =
    if i = 2 ∧ j = 0 then matOne R n else if i = 3 ∧ j = 1 then matOne R n else
    if i = 3 ∧ j = 2 then B else matZero R n := by
  fin_cases i <;> fin_cases j <;> rfl

lemma shape
    (u : bmMul R n Q (wildU R n A) = bmMul R n (wildU R n C) Q)
    (v : bmMul R n Q (wildV R n B) = bmMul R n (wildV R n D) Q) :
    Q 0 1 = matZero R n ∧ Q 0 2 = matZero R n ∧ Q 0 3 = matZero R n ∧
    Q 1 3 = matZero R n ∧ Q 2 3 = matZero R n ∧
    Q 1 2 = matZero R n ∧ Q 2 1 = matZero R n ∧
    Q 1 1 = Q 0 0 ∧ Q 2 2 = Q 0 0 ∧ Q 3 3 = Q 0 0 ∧
    matMul R n (Q 0 0) A = matMul R n C (Q 0 0) ∧
    matMul R n (Q 0 0) B = matMul R n D (Q 0 0) := by
  have a := entry u 0 0
  have b := entry v 0 0
  have c := entry u 0 2
  have d := entry u 1 2
  have e := entry v 2 1
  have f := entry v 1 0
  have g := entry u 2 0
  have i := entry u 1 0
  have j := entry v 2 0
  have k := entry u 3 2
  have l := entry u 3 1
  have m := entry v 3 2
  simp [bmMul, wu, wv, zo, oz, io, oi, az, za] at a b c d e f g i j k l m
  rw [b] at d
  rw [a] at e
  simp [f, j, oz, za] at k
  refine ⟨a,b,c,d,e,f,g,i,j,k,?_,?_⟩
  · simpa [k, i, g, az] using l
  · simpa [k, j, f, za] using m

def diag (P : Mat R n) : BlockMat4 R n := fun i j => if i = j then P else matZero R n

lemma dm (P T : Mat R n) : bmMul R n (diag P) (diag T) = diag (matMul R n P T) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [bmMul, diag, zo, oz, za, az]

set_option maxHeartbeats 1500000 in
lemma liftPair {P : Mat R n} (u : matMul R n P A = matMul R n C P)
    (v : matMul R n P B = matMul R n D P) :
    bmMul R n (diag P) (wildU R n A) = bmMul R n (wildU R n C) (diag P) ∧
    bmMul R n (diag P) (wildV R n B) = bmMul R n (wildV R n D) (diag P) := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bmMul, diag, wu, wv, zo, oz, io, oi, za, az, u, v]

lemma conjPair : BlockConj R n (wildU R n A) (wildV R n B) (wildU R n C) (wildV R n D) ↔
    PairConj R n A B C D := by
  constructor
  · rintro ⟨X,Y,_,h,u,v⟩
    obtain ⟨a,b,c,_,_,_,_,_,_,_,l,m⟩ := shape u v
    have t := entry h 0 0
    simp [bmMul, bmOne, a,b,c,zo,az] at t
    refine ⟨X 0 0,Y 0 0,?_,t,l,m⟩
    apply mi
    rw [mm, mo, mul_eq_one_comm, ← mm, t, mo]
  · rintro ⟨P,T,h,k,u,v⟩
    refine ⟨diag P,diag T,?_,?_,liftPair u v⟩
    · rw [dm,h]; rfl
    · rw [dm,k]; rfl

set_option maxHeartbeats 1500000 in
lemma indec : BlockIndec R n (wildU R n A) (wildV R n B) ↔ PairIndec R n A B := by
  constructor
  · intro H P p u v
    obtain ⟨s,t⟩ := liftPair u v
    exact (H (diag P) (by rw [dm,p]) s t).imp (fun h => entry h 0 0) (fun h => entry h 0 0)
  intro H X h u v
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩ := shape u v
  have t := entry h 0 0
  simp [bmMul,a,b,c,zo,az] at t
  have r := entry h 1 0
  have s := entry h 2 0
  have w := entry h 3 1
  have y := entry h 3 2
  have z := entry h 3 0
  simp [bmMul,a,b,d,e,f,g,i,j,k,zo,oz,az,za] at r s w y z
  rcases H _ t l m with q | q
  · simp [q,zo,oz,za] at r s w y
    simp [q,← r,← s,zo,oz,za] at z
    left
    funext x y'
    fin_cases x <;> fin_cases y' <;>
      simp [bmZero,a,b,c,d,e,f,g,i,j,k,q,← r,← s,← w,← y,← z]
  · simp [q,io,oi] at r s w y
    have R₁ := twice r
    have S₁ := twice s
    have W₁ := twice w
    have Y₁ := twice y
    simp [q,R₁,S₁,io,oi,oz,az,za] at z
    have Z₁ := twice z
    right
    funext x y'
    fin_cases x <;> fin_cases y' <;>
      simp [bmOne,a,b,c,d,e,f,g,i,j,k,q,R₁,S₁,W₁,Y₁,Z₁]

lemma unitB (X : BlockMat4 R n) : bmPow R n X 1 = X := by
  funext i j
  fin_cases i <;> simp [bmPow,bmMul,bmOne,io,zo,za,az]

lemma zeroB (X : BlockMat4 R n) : bmMul R n (bmZero R n) X = bmZero R n := by
  funext i j
  simp [bmMul,bmZero,zo,za]

set_option maxHeartbeats 1500000 in
lemma powers (A B : Mat R n) (m : ℕ) (hm : 2 ≤ m) :
    bmMul R n (bmPow R n (wildU R n A) m) (bmPow R n (wildV R n B) m) = bmZero R n := by
  have sq (X : BlockMat4 R n) : bmPow R n X 2 = bmMul R n X X := by
    rw [bmPow, unitB]
  rcases hm.eq_or_lt with h | h
  · subst m
    rw [sq,sq]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [bmMul,bmZero,wu,wv,zo,oz,io,oi,az,za]
  have z : bmPow R n (wildU R n A) m = bmZero R n := by
    clear hm
    induction m, h using Nat.le_induction with
    | base =>
      rw [bmPow,sq]
      funext i j
      fin_cases i <;> fin_cases j <;> simp [bmMul,bmZero,wu,zo,oz,io,oi,az,za]
    | succ k _ ih => rw [bmPow,ih,zeroB]
  rw [z,zeroB]

lemma vec (X : Mat R n) (v : Fin n → R.Carrier) : matVec R n X v = (M X).mulVec v := by
  funext i; exact fs _

lemma scalar (X Y : Mat R 1) : matMul R 1 X Y 0 0 = R.mul (X 0 0) (Y 0 0) := by
  exact R.zero_add _

lemma recover {X Y : Mat R 1} {a b : R.Carrier} (h : matMul R 1 Y X = matOne R 1)
    (u : matMul R 1 X (scalarMat R a) = matMul R 1 (scalarMat R b) X) : a = b := by
  have t := congrFun (congrFun h 0) 0
  have s := congrFun (congrFun u 0) 0
  rw [scalar] at t
  rw [scalar,scalar] at s
  change R.mul (Y 0 0) (X 0 0) = R.one at t
  change R.mul (X 0 0) a = R.mul b (X 0 0) at s
  rw [R.mul_comm b] at s
  have e := congrArg (R.mul (Y 0 0)) s
  rwa [← R.mul_assoc, ← R.mul_assoc, t, R.one_mul, R.one_mul] at e

lemma nz (S : CommRingData) : S.neg S.zero = S.zero :=
  (S.zero_add _).symm.trans (S.add_neg _)
lemma zm (S : CommRingData) (x : S.Carrier) : S.mul S.zero x = S.zero :=
  (S.mul_comm _ _).trans (mz _ _)
lemma zp (S : CommRingData) (k : ℕ) (h : 0 < k) : crPow S S.zero k = S.zero := by
  cases k with
  | zero => omega
  | succ k => rw [crPow,mz]

end NodeProof

open NodeProof

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_25407.main := by
  refine ⟨?_,?_,?_,fun _ _ _ _ _ _ => conjPair,?_,?_⟩
  · intro R
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp [nodalCubic,zm,R.zero_add,nz]
    · simp [nodalCubicDx,zm,mz,R.zero_add,nz]
    · simp [nodalCubicDy,zm,mz]
    · simp [nodalCubicDz,zm,R.zero_add,nz]
    · intro x y
      change y * y + -(x * x) = (y + -x) * (y + x)
      ring
    · intro m hm x y z h
      simp [thickCubicDx,thickCubicDy,thickCubicDz,h,zp R m (by omega),
        zp R (m-1) (by omega),mz,zm]
  · intro R n U V uv vu inj y x₁ x₂ h₁ h₂
    apply inj
    have hu : M U * M V = 0 := by rw [← mm,uv]; rfl
    have hv : M V * M U = 0 := by rw [← mm,vu]; rfl
    rw [vec] at h₁ h₂ ⊢
    change (M U + M V).mulVec y = 0
    rw [Matrix.add_mulVec]
    conv_lhs =>
      lhs
      rw [h₂,Matrix.mulVec_mulVec,hu,Matrix.zero_mulVec]
    rw [h₁,Matrix.mulVec_mulVec,hv,Matrix.zero_mulVec,add_zero]
  · intro R n A B
    refine ⟨?_,powers A B,?_,indec⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [bmMul,wu,wv,zo,oz,io,oi,az,za]
    · intro h hn e
      have t := entry e 3 0
      simp [bmMul,bmZero,wu,wv,oz,zo,io,za,az] at t
      let i : Fin n := ⟨0,hn⟩
      apply h
      simpa [matOne,matZero] using congrFun (congrFun t i) i
  · intro R a b c d
    rw [conjPair]
    constructor
    · rintro ⟨X,Y,h,_,u,v⟩
      exact ⟨recover h u,recover h v⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨matOne R 1,matOne R 1,io _,io _,by rw [io,oi],by rw [io,oi]⟩
  · intro R H a b
    apply indec.mpr
    intro X h _ _
    have t := congrFun (congrFun h 0) 0
    rw [scalar] at t
    rcases H _ t with e | e
    · left; funext i j; fin_cases i; fin_cases j; exact e
    · right; funext i j; fin_cases i; fin_cases j; exact e
