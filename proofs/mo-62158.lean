import OMAStatements.S_mo_62158
import Mathlib

open OMA.S_mo_62158

namespace SerreProof

noncomputable section

local instance dataRing (C : CommRingData) : CommRing C.R :=
  letI : Zero C.R := ⟨C.zero⟩
  letI : One C.R := ⟨C.one⟩
  letI : Add C.R := ⟨C.add⟩
  letI : Neg C.R := ⟨C.neg⟩
  letI : Mul C.R := ⟨C.mul⟩
  CommRing.ofMinimalAxioms C.add_assoc C.zero_add
    (fun a => (C.add_comm _ _).trans (C.add_neg a))
    C.mul_assoc C.mul_comm C.one_mul C.left_distrib

lemma plus (C : CommRingData) (x y : C.R) : C.add x y = x + y := rfl
lemma times (C : CommRingData) (x y : C.R) : C.mul x y = x * y := rfl
lemma minus (C : CommRingData) (x : C.R) : C.neg x = -x := rfl
lemma unit (C : CommRingData) : C.one = 1 := rfl
lemma nil (C : CommRingData) : C.zero = 0 := rfl

lemma obstruction (C : CommRingData) (h2 : (2 : C.R) ≠ 0)
    (f : QuatZToMat2Hom C) :
    ∃ x y z : C.R, z ≠ 0 ∧ x*x + y*y + z*z = 0 := by
  let i : Quat ℤ := ⟨0, 1, 0, 0⟩
  let j : Quat ℤ := ⟨0, 0, 1, 0⟩
  let o := Quat.zero intCommRing
  let e := Quat.one intCommRing
  let I := f.toFun i
  let J := f.toFun j
  have hz : (f.toFun o).a11 = 0 := by
    have h := congrArg Mat2.a11 (f.map_add o o)
    change (f.toFun o).a11 = (f.toFun o).a11 + (f.toFun o).a11 at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have sq (u : Quat ℤ)
      (hu : Quat.add intCommRing (Quat.mul intCommRing u u) e = o) :
      (f.toFun u).a11 * (f.toFun u).a11 + (f.toFun u).a12 * (f.toFun u).a21 + 1 = 0 := by
    erw [← hu, f.map_add, f.map_mul, show f.toFun e = _ from f.map_one] at hz
    exact hz
  have hi : I.a11 * I.a11 + I.a12 * I.a21 + 1 = 0 := sq i (by rfl)
  have hj : J.a11 * J.a11 + J.a12 * J.a21 + 1 = 0 := sq j (by rfl)
  have ha : I.a11 * J.a11 + I.a12 * J.a21 + (J.a11 * I.a11 + J.a12 * I.a21) = 0 := by
    have h : Quat.add intCommRing (Quat.mul intCommRing i j) (Quat.mul intCommRing j i) = o := by rfl
    erw [← h, f.map_add, f.map_mul, f.map_mul] at hz
    exact hz
  let k := I.a21 * J.a11 - J.a21 * I.a11
  have hk : k*k + I.a21*I.a21 + J.a21*J.a21 = 0 := by
    dsimp [k]
    linear_combination J.a21^2 * hi + I.a21^2 * hj - I.a21 * J.a21 * ha
  by_cases h : J.a21 = 0
  · by_cases g : I.a21 = 0
    · simp only [h, g, mul_zero, add_zero] at hi hj ha
      exfalso
      apply h2
      linear_combination I.a11 * J.a11 * ha - 2 * J.a11^2 * hi + 2 * hj
    · exact ⟨k, J.a21, I.a21, g, by linear_combination hk⟩
  · exact ⟨k, I.a21, J.a21, h, hk⟩

def restrictZ (C : CommRingData) (f : QuatQToMat2Hom C) : QuatZToMat2Hom C where
  toFun x := f.toFun ⟨x.q0, x.q1, x.q2, x.q3⟩
  map_one := by simpa [Quat.one, intCommRing, ratCommRing] using f.map_one
  map_add x y := by erw [← f.map_add]; simp [Quat.add, intCommRing, ratCommRing]
  map_mul x y := by erw [← f.map_mul]; simp [Quat.mul, intCommRing, ratCommRing]

lemma ordered (K : OrderedFieldData) : ¬ Nonempty (QuatQToMat2Hom K.toCommRingData) := by
  rintro ⟨f⟩
  have two : (2 : K.R) ≠ 0 := by
    rw [one_add_one_eq_two.symm]
    intro h
    exact K.not_pos_zero ((congrArg K.pos h).mp (show K.pos (1 + 1) from K.pos_add _ _ K.pos_one K.pos_one))
  obtain ⟨x,y,z,hz,h⟩ := obstruction _ two (restrictZ _ f)
  have sq (t : K.R) (ht : t ≠ 0) : K.pos (t*t) := by
    rcases K.pos_trichotomy t with hp|hp|hp
    · exact K.pos_mul _ _ hp hp
    · exact (ht hp).elim
    · rw [← neg_mul_neg t t]
      exact K.pos_mul _ _ hp hp
  have step (t u : K.R) (hu : K.pos u) : K.pos (t*t + u) := by
    by_cases ht : t = 0
    · simpa [ht] using hu
    · exact K.pos_add _ _ (sq t ht) hu
  rw [add_assoc] at h
  exact K.not_pos_zero ((congrArg K.pos h).mp (step x _ (step y _ (sq z hz))))

lemma divQ (x : Quat ℚ) (hx : x ≠ Quat.zero ratCommRing) :
    ∃ y : Quat ℚ, Quat.mul ratCommRing x y = Quat.one ratCommRing ∧
      Quat.mul ratCommRing y x = Quat.one ratCommRing := by
  obtain ⟨a,b,c,d⟩ := x
  let n := a^2 + b^2 + c^2 + d^2
  have hn : n ≠ 0 := by
    unfold n
    intro h
    apply hx
    have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg b]
    subst a b c d
    rfl
  refine ⟨⟨a/n,-b/n,-c/n,-d/n⟩, ?_, ?_⟩ <;>
    simp [Quat.mul, Quat.one, ratCommRing] <;> repeat' constructor
  all_goals field_simp <;> unfold n <;> ring

lemma evenSquares (a b c : ℕ) (h : 4 ∣ a*a+b*b+c*c) : 2 ∣ a := by
  have sq (x : ℕ) : x*x % 4 = x % 2 := by
    rw [Nat.mul_mod]
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with h|h|h|h <;> rw [h] <;> omega
  have := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, Nat.add_mod (a*a), sq, sq, sq] at this
  omega

lemma descent (n a b c : ℕ) (h : 2^(n+n) ∣ a*a+b*b+c*c) : 2^n ∣ a := by
  induction n generalizing a b c with
  | zero => simp
  | succ n ih =>
    rw [show n+1+(n+1) = 2+(n+n) by omega, pow_add] at h
    have d : 4 ∣ a*a+b*b+c*c := dvd_trans (dvd_mul_right _ _) h
    obtain ⟨x, rfl⟩ := evenSquares a b c d
    obtain ⟨y, rfl⟩ := evenSquares b (2*x) c (by rwa [add_comm (b*b)])
    obtain ⟨z, rfl⟩ := evenSquares c (2*x) (2*y) (by rwa [add_assoc, add_comm (c*c)])
    rw [show 2*x*(2*x)+2*y*(2*y)+2*z*(2*z) = 2^2*(x*x+y*y+z*z) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih x y z (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2^2) h))

local instance zRing : CommRing Z2 := dataRing z2CommRing

lemma zeq (x y : Z2) : x.seq = y.seq → x = y := by
  cases x
  cases y
  intro e
  cases e
  rfl

lemma zext (x : Z2) (h : ∀ n, x.seq n = 0) : x = 0 :=
  zeq _ _ (funext h)

lemma low (x : Z2) (n k : ℕ) : x.seq (n+k) % 2^n = x.seq n := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt (x.lt_pow n)
  | succ k ih =>
    rw [← Nat.mod_mod_of_dvd _ (show 2^n ∣ 2^(n+k) from pow_dvd_pow _ (by omega)),
        ← Nat.add_assoc, x.compat, ih]

lemma zFirst (x y z : Z2) (h : x*x+y*y+z*z = 0) : x = 0 := by
  apply zext
  intro n
  rw [← low x n n]
  apply Nat.mod_eq_zero_of_dvd
  apply descent n _ (y.seq (n+n)) (z.seq (n+n))
  have g := congrArg (fun t : Z2 => t.seq (n+n)) h
  have a (v w : Z2) (k : ℕ) : (v+w).seq k = (v.seq k+w.seq k)%2^k := rfl
  have m (v w : Z2) (k : ℕ) : (v*w).seq k = (v.seq k*w.seq k)%2^k := rfl
  simp only [a,m,← Nat.add_mod] at g
  exact Nat.dvd_of_mod_eq_zero g

def den (n : ℕ) := Z2.ofNat (2^n)

lemma den_add (n m : ℕ) : den (n+m) = den n * den m := by
  apply zeq
  funext k
  change 2^(n+m) % 2^k = (2^n % 2^k * (2^m % 2^k)) % 2^k
  rw [← Nat.mul_mod, pow_add]

lemma cancelDen (n : ℕ) (x : Z2) : den n * x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact mul_zero _⟩
  apply zext
  intro k
  rw [← low x k n]
  have g := congrArg (fun t : Z2 => t.seq (k+n)) h
  change (2^n % 2^(k+n) * x.seq (k+n)) % 2^(k+n) = 0 at g
  rw [Nat.mod_mul_mod] at g
  have d := Nat.dvd_of_mod_eq_zero g
  rw [pow_add, mul_comm (2^k)] at d
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^n) d)

local instance qRing : CommRing Q2 := dataRing q2CommRing

def frac (x : Z2) (n : ℕ) : Q2 := Quot.mk Q2Rel (x,n)

def vanish : Q2 → Prop := Quot.lift (fun p => p.1 = Z2.zero) (by
  intro p q e
  change den q.2 * p.1 = den p.2 * q.1 at e
  change (p.1 = 0) = (q.1 = 0)
  rw [← cancelDen q.2 p.1, e, cancelDen])

lemma fracZero (x : Z2) (n : ℕ) : frac x n = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · change vanish (frac x n)
    rw [h]
    rfl
  · rintro rfl
    apply Quot.sound
    change den 0 * 0 = den n * 0
    simp

lemma qFirst (x y z : Q2) (h : x*x+y*y+z*z = 0) : x = 0 := by
  revert h
  refine Quot.inductionOn x (fun ⟨a,i⟩ => Quot.inductionOn y (fun ⟨b,j⟩ =>
    Quot.inductionOn z (fun ⟨c,k⟩ => ?_)))
  change frac (den (k+k) * (den (j+j) * (a*a) + den (i+i) * (b*b)) +
      den (i+i+(j+j)) * (c*c)) (i+i+(j+j)+(k+k)) = 0 → frac a i = 0
  rw [fracZero, fracZero, den_add (i+i), den_add, den_add, den_add]
  intro e
  have g := zFirst (den k * (den j * a)) (den k * den i * b) (den i * den j * c)
    (by linear_combination e)
  simpa only [cancelDen] using g

lemma qAniso (x y z : Q2) (h : x*x+y*y+z*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨qFirst x y z h, qFirst y x z (by linear_combination h),
    qFirst z x y (by linear_combination h)⟩

lemma halfQ : (2 : Q2) * frac 1 1 = 1 := by
  rw [← one_add_one_eq_two]
  apply Quot.sound
  change den 0 * ((den 0 * 1 + den 0 * 1) * 1) = den 1 * 1
  have d : den 0 = 1 := rfl
  rw [d, one_mul, mul_one, mul_one, mul_one]
  change Z2.add Z2.one Z2.one = Z2.ofNat 2
  apply zeq
  funext k
  exact (Nat.add_mod 1 1 (2^k)).symm

lemma qNo : ¬ Nonempty (QuatQToMat2Hom q2CommRing) := by
  rintro ⟨f⟩
  have two : (2 : Q2) ≠ 0 := by
    intro e
    have g := halfQ
    rw [e, zero_mul] at g
    have t := (fracZero 1 0).mp g.symm
    exact absurd (congrArg (fun a : Z2 => a.seq 1) t) (by decide)
  obtain ⟨x,y,z,hz,h⟩ := obstruction _ two (restrictZ _ f)
  exact hz (qAniso x y z h).2.2

abbrev Vec (n : ℕ) := Fin n → ℚ

set_option maxHeartbeats 900000 in
lemma dimension {n : ℕ} (hn : 0 < n) (M : QuatModQ n) : 4 ≤ n := by
  let I : Vec n →ₗ[ℚ] Vec n :=
    { toFun := M.opI
      map_add' := fun x y => funext (M.opI_add x y)
      map_smul' := fun c x => funext (M.opI_smul c x) }
  let J : Vec n →ₗ[ℚ] Vec n :=
    { toFun := M.opJ
      map_add' := fun x y => funext (M.opJ_add x y)
      map_smul' := fun c x => funext (M.opJ_smul c x) }
  have hi (x) : I (I x) = -x := funext (M.opI_sq x)
  have hj (x) : J (J x) = -x := funext (M.opJ_sq x)
  have ha (x) : J (I x) = - I (J x) := by
    funext k
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (M.opIJ_anti x k))
  let w : Vec n := fun _ => 1
  let F : Vec 4 →ₗ[ℚ] Vec n :=
    { toFun := fun x => x 0 • w + x 1 • I w + x 2 • J w + x 3 • I (J w)
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x h
    let k : Fin n := ⟨0,hn⟩
    have e0 := congrFun h k
    have e1 := congrFun (congrArg I h) k
    have e2 := congrFun (congrArg J h) k
    have e3 := congrFun (congrArg I (congrArg J h)) k
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      hi, hj, ha, map_neg, map_zero, neg_neg, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, show w k = 1 from rfl] at e0 e1 e2 e3
    have e : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by
      linear_combination x 0 * e0 - x 1 * e1 - x 2 * e2 - x 3 * e3
    funext i
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  simpa [Vec] using LinearMap.finrank_le_finrank_of_injective inj

def regular : QuatModQ 4 where
  opI x := ![-x 1,x 0,-x 3,x 2]
  opJ x := ![-x 2,x 3,x 0,-x 1]
  opI_add x y k := by fin_cases k <;> simp <;> ring
  opI_smul c x k := by fin_cases k <;> simp
  opJ_add x y k := by fin_cases k <;> simp <;> ring
  opJ_smul c x k := by fin_cases k <;> simp
  opI_sq x k := by fin_cases k <;> simp
  opJ_sq x k := by fin_cases k <;> simp
  opIJ_anti x k := by fin_cases k <;> simp

variable (C : CommRingData) (u v : C.R)

def rep (x : Quat C.R) : Mat2 C.R :=
  ⟨x.q0 + u*x.q2 - v*x.q3, -x.q1 + v*x.q2 + u*x.q3,
   x.q1 + v*x.q2 + u*x.q3, x.q0 - u*x.q2 + v*x.q3⟩

lemma repOne : rep C u v (Quat.one C) = Mat2.one C := by
  simp [rep, Quat.one, Mat2.one, nil, unit]

lemma repAdd (x y : Quat C.R) :
    rep C u v (Quat.add C x y) = Mat2.add C (rep C u v x) (rep C u v y) := by
  simp only [rep, Quat.add, Mat2.add, plus, Mat2.mk.injEq]
  and_intros <;> ring

set_option maxHeartbeats 1000000 in
lemma repMul (h : u*u+v*v+1 = 0) (x y : Quat C.R) :
    rep C u v (Quat.mul C x y) = Mat2.mul C (rep C u v x) (rep C u v y) := by
  simp only [rep, Quat.mul, Mat2.mul, plus, times, minus, Mat2.mk.injEq]
  and_intros
  · linear_combination -(x.q2*y.q2+x.q3*y.q3)*h
  · linear_combination (x.q3*y.q2-x.q2*y.q3)*h
  · linear_combination (x.q2*y.q3-x.q3*y.q2)*h
  · linear_combination -(x.q2*y.q2+x.q3*y.q3)*h

def back (t : C.R) (M : Mat2 C.R) : Quat C.R :=
  ⟨t*(M.a11+M.a22), t*(M.a21-M.a12),
   -t*(u*(M.a11-M.a22)+v*(M.a12+M.a21)),
   t*(v*(M.a11-M.a22)-u*(M.a12+M.a21))⟩

set_option maxHeartbeats 1000000 in
def splitIso (h : u*u+v*v+1 = 0) (t : C.R) (ht : 2*t = 1) : QuatMat2Iso C where
  toFun := rep C u v
  invFun := back C u v t
  left_inv x := by
    obtain ⟨a,b,c,d⟩ := x
    simp only [rep, back, Quat.mk.injEq]
    and_intros
    · linear_combination a*ht
    · linear_combination b*ht
    · linear_combination c*ht - 2*t*c*h
    · linear_combination d*ht - 2*t*d*h
  right_inv M := by
    obtain ⟨a,b,c,d⟩ := M
    simp only [rep, back, Mat2.mk.injEq]
    and_intros
    · linear_combination a*ht - t*(a-d)*h
    · linear_combination b*ht - t*(b+c)*h
    · linear_combination c*ht - t*(b+c)*h
    · linear_combination d*ht + t*(a-d)*h
  map_one := repOne C u v
  map_add := repAdd C u v
  map_mul := repMul C u v h
  map_smul a x := by
    simp only [rep, Mat2.smul, Quat.smul, times, Mat2.mk.injEq]
    and_intros <;> ring

lemma omegaIso (t : C.R) (ht : 2*t = 1) : Nonempty (QuatMat2Iso (adjOmegaRing C)) := by
  refine ⟨splitIso (adjOmegaRing C) (C.one,C.one) (C.zero,C.one) ?_ (t,C.zero) ?_⟩
  · let A := adjOmegaRing C
    change A.add (A.add (A.mul (C.one,C.one) (C.one,C.one))
      (A.mul (C.zero,C.one) (C.zero,C.one))) A.one = A.zero
    dsimp only [A, adjOmegaRing]
    simp [times, plus, minus, nil, unit]
    <;> ring
  · erw [← one_add_one_eq_two, add_mul, one_mul]
    change (C.add t t, C.add C.zero C.zero) = (C.one,C.zero)
    simpa [plus, nil, unit, ← two_mul] using ht

def liftInt (x : Quat ℤ) : Quat C.R := ⟨x.q0,x.q1,x.q2,x.q3⟩

def repInt (h : u*u+v*v+1 = 0) : QuatZToMat2Hom C where
  toFun x := rep C u v (liftInt C x)
  map_one := by simpa [liftInt, Quat.one, intCommRing, nil, unit] using repOne C u v
  map_add x y := by
    erw [← repAdd]
    congr 1
    simp [liftInt, Quat.add, intCommRing, plus]
  map_mul x y := by
    erw [← repMul C u v h]
    congr 1
    simp [liftInt, Quat.mul, intCommRing, plus, minus, times]

lemma oddCase (p : ℕ) (hp : IsOddPrime p) :
    (∃ x y : ℕ, x < p ∧ y < p ∧ (x*x+y*y+1) % p = 0) ∧
      Nonempty (QuatZToMat2Hom (zModCommRing p (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp.1))) := by
  have h3 := hp.1
  haveI : Fact p.Prime := ⟨Nat.prime_def_lt'.mpr ⟨by omega,
    fun d hd hdp he => hp.2 d hd hdp (Nat.mod_eq_zero_of_dvd he)⟩⟩
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (-1)
  have e : (a.val*a.val+b.val*b.val+1) % p = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [ZMod.natCast_zmod_val, ← pow_two, h]
  refine ⟨⟨a.val,b.val,a.val_lt,b.val_lt,e⟩, ⟨repInt (zModCommRing p (by omega))
    ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩ ?_⟩⟩
  apply Fin.ext
  change (((a.val*a.val % p + b.val*b.val % p) % p) + 1 % p) % p = 0
  rwa [← Nat.add_mod (a.val*a.val), ← Nat.add_mod]

lemma domainCase (D : DomainCharNe2) (h : Nonempty (QuatZToMat2Hom D.toCommRingData)) :
    ∃ x y z : D.R, z ≠ D.zero ∧
      D.add (D.add (D.mul x x) (D.mul y y)) (D.mul z z) = D.zero := by
  obtain ⟨f⟩ := h
  exact obstruction D.toCommRingData (by rw [← one_add_one_eq_two]; exact D.two_ne_zero) f

lemma omegaRat : Nonempty (QuatMat2Iso qOmegaCommRing) :=
  omegaIso ratCommRing (1/2 : ℚ) (by
    rw [← one_add_one_eq_two]
    change ((1:ℚ)+1)*(1/2) = 1
    norm_num)

lemma omegaQ : Nonempty (QuatMat2Iso q2OmegaCommRing) :=
  omegaIso q2CommRing (frac 1 1) halfQ

end

end SerreProof

open SerreProof

theorem OMA.solution : type_of% @OMA.S_mo_62158.main := by
  refine ⟨⟨divQ, domainCase, ordered, ordered ratOrderedField⟩, ⟨qAniso, qNo⟩,
    ⟨?_, ?_, ?_, ⟨regular⟩⟩, ⟨omegaRat, omegaQ⟩, oddCase⟩
  all_goals
    rintro ⟨M⟩
    have := dimension (by decide) M
    omega
