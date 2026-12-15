import OMAStatements.S_mo_479717
import Mathlib

open OMA.S_mo_479717
namespace Lift479
abbrev CR := OMA.S_mo_479717.CommRing
variable {R : CR} {n : ℕ} {J : SqZeroIdeal R}

scoped instance inst (R : CR) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

abbrev M (R : CR) (n : ℕ) := Matrix (Fin n) (Fin n) R.Carrier
def f (A : Mat R n) : M R n := Matrix.of A

lemma inj : Function.Injective (@f R n) := fun _ _ h => congrArg (fun A i j => A i j) h
lemma fa (A B : Mat R n) : f (matAdd A B) = f A + f B := rfl
lemma fs (k : ℕ) (g : Fin k → R.Carrier) : sumFin R k g = ∑ i, g i := by
  induction k with
  | zero => simp [sumFin]; rfl
  | succ k ih => rw [sumFin, Fin.sum_univ_succ, ih]; rfl
lemma fm (A B : Mat R n) : f (matMul A B) = f A * f B := by
  ext i j
  exact fs n _
lemma fi : f (matId R n) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

def D (J : SqZeroIdeal R) (A : M R n) := ∀ i j, J.mem (A i j)
lemma dm (m : LieMat J n) : D J (f m.mat) := m.entries_mem
lemma ds (g : Fin n → R.Carrier) (h : ∀ i, J.mem (g i)) : J.mem (∑ i, g i) := by
  rw [← fs]
  induction n with
  | zero => exact J.zero_mem
  | succ k ih => exact J.add_mem (h 0) (ih _ (fun i => h i.succ))

variable {X Y : M R n}
lemma D.left (h : D J X) (A : M R n) : D J (A * X) :=
  fun _ j => ds _ (fun k => J.mul_mem_left _ (h k j))
lemma D.right (h : D J X) (A : M R n) : D J (X * A) := by
  intro i j
  rw [Matrix.mul_apply]
  apply ds
  intro k
  rw [mul_comm]
  exact J.mul_mem_left _ (h i k)
lemma D.kill (h : D J X) (g : D J Y) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  exact fun k _ => J.sq_zero (h i k) (g k j)

lemma mi (A : GLMat R n) : f A.mat * f A.inv = 1 := by rw [← fm, A.mul_inv, fi]
lemma im (A : GLMat R n) : f A.inv * f A.mat = 1 := by rw [← fm, A.inv_mul, fi]
lemma da (A : GLMat R n) (m : LieMat J n) : D J (f (adMat A m)) := by
  rw [adMat, fm, fm]
  exact ((dm m).left _).right _
lemma congAct (m : LieMat J n) (A : Mat R n) : MatCong J (lieActMat m A) A := by
  intro i j
  change J.mem ((A i j + matMul m.mat A i j) + -A i j)
  rw [add_comm (A i j), add_assoc, add_neg_cancel, add_zero]
  have h := (dm m).right (f A)
  rw [← fm] at h
  exact h i j

lemma cancel (A : GLMat R n) (h : X * f A.mat = Y * f A.mat) : X = Y := by
  simpa only [mul_assoc, mi, mul_one] using congrArg (· * f A.inv) h

lemma intertwine (A : GLMat R n) (m : LieMat J n) :
    f (adMat A m) * f A.mat = f A.mat * f m.mat := by
  rw [adMat, fm, fm, mul_assoc, im, mul_one]

lemma liftInv (A : GLMat R n) (x : M R n) (h : x * x = 0) :
    ∃ y : M R n, (f A.mat + x * f A.mat) * y = 1 ∧ y * (f A.mat + x * f A.mat) = 1 := by
  refine ⟨f A.inv * (1 - x), ?_, ?_⟩
  · rw [← mul_assoc, add_mul, mul_assoc, mi, mul_one, mul_sub, mul_one, add_mul, one_mul, h]
    abel
  · rw [mul_assoc, sub_mul, one_mul, mul_add, ← mul_assoc, h, zero_mul, add_zero,
      add_sub_cancel_right, im]

lemma pert (A : GLMat R n) (B : M R n) (m l : LieMat J n) (e : LieMat J n) :
    (f A.mat + f m.mat * f A.mat) * (B + f l.mat * B) + f e.mat =
    f A.mat * B + f e.mat + (f m.mat + f (adMat A l)) * (f A.mat * B + f e.mat) := by
  rw [add_mul, mul_add, mul_add, ← mul_assoc _ (f l.mat) B,
      ← mul_assoc _ (f l.mat) B, ((dm m).right _).kill (dm l), zero_mul,
      add_mul, mul_add (f m.mat) _ (f e.mat), mul_add (f (adMat A l)),
      (dm m).kill (dm e), (da A l).kill (dm e), ← mul_assoc (f (adMat A l)),
      intertwine, mul_assoc (f m.mat)]
  abel

lemma expansion (m : AlphaPDer J) (x : R.Carrier) (k : ℕ) :
    rpow R (alphaPAct m x) (k+1) =
    rpow R x (k+1) + rnsmul R (k+1) R.one * rpow R x k * m.valT := by
  have hz : m.valT * m.valT = 0 := J.sq_zero m.valT_mem m.valT_mem
  induction k with
  | zero =>
    change (x + m.valT) * 1 = x * 1 + (1 + 0) * 1 * m.valT
    simp
  | succ k ih =>
    rw [rpow, ih]
    change (x + m.valT) * (x * rpow R x k + rnsmul R (k+1) R.one * rpow R x k * m.valT) =
      x * (x * rpow R x k) + (1 + rnsmul R (k+1) R.one) * (x * rpow R x k) * m.valT
    ring_nf
    simp only [sq, hz, zero_mul, add_zero]

def bit : CR where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

def dual (S : CR) : CR where
  Carrier := S.Carrier × S.Carrier
  zero := (0,0)
  one := (1,0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1,-a.2)
  mul a b := (a.1 * b.1, a.1 * b.2 + a.2 * b.1)
  add_assoc := by intros; apply Prod.ext <;> dsimp <;> ring
  zero_add := by intros; simp
  add_neg := by intros; simp
  add_comm := by intros; apply Prod.ext <;> dsimp <;> ring
  mul_assoc := by intros; apply Prod.ext <;> dsimp <;> ring
  one_mul := by intros; simp
  mul_comm := by intros; apply Prod.ext <;> dsimp <;> ring
  left_distrib := by intros; apply Prod.ext <;> dsimp <;> ring

def idealD (S : CR) : SqZeroIdeal (dual S) where
  mem a := a.1 = 0
  zero_mem := rfl
  add_mem := by intro a b ha hb; change a.1 + b.1 = 0; rw [ha,hb,add_zero]
  neg_mem := by intro a ha; change -a.1 = 0; rw [ha,neg_zero]
  mul_mem_left := by intro r a ha; change r.1 * a.1 = 0; rw [ha,mul_zero]
  sq_zero := by
    intro a b ha hb
    change (a.1 * b.1, a.1 * b.2 + a.2 * b.1) = (0,0)
    rw [ha,hb,zero_mul,zero_mul,mul_zero,add_zero]

def swapM : Mat (dual bit) 2 := fun i j =>
  if i = j then (false,false) else (true,false)

lemma swapSq : matMul swapM swapM = matId (dual bit) 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

def swapG : GLMat (dual bit) 2 := ⟨swapM, swapM, swapSq, swapSq⟩
def diagM : LieMat (idealD bit) 2 where
  mat i j := (false, decide (i = 0 ∧ j = 0))
  entries_mem := by intros; rfl

lemma ex3 :
    ∃ (R : CR) (J : SqZeroIdeal R) (x y : R.Carrier) (m l : AlphaPDer J),
      rnsmul R 2 R.one = R.zero ∧ IsAlphaP R 2 x ∧ IsAlphaP R 2 y ∧
      R.add (R.add x (R.mul m.valT x)) (R.add y (R.mul l.valT y)) ≠
        R.add (R.add x y) (R.mul (R.add m.valT l.valT) (R.add x y)) := by
  refine ⟨dual (dual bit), idealD (dual bit), ((false,true),(false,false)),
    ((false,false),(false,false)), ⟨((false,false),(false,false)),rfl⟩,
    ⟨((false,false),(true,false)),rfl⟩, rfl, rfl, rfl, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun z : (dual (dual bit)).Carrier => z.2.2) h)

lemma ex4 :
    ∃ (R : CR) (J : SqZeroIdeal R) (A B : GLMat R 2) (m l : LieMat J 2),
      matMul (lieActMat m A.mat) (lieActMat l B.mat) ≠
        lieActMat (lieAdd m l) (matMul A.mat B.mat) := by
  refine ⟨dual bit, idealD bit, swapG, swapG, lieZero _ _, diagM, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun A : Mat (dual bit) 2 => (A 0 0).2) h)

end Lift479
open Lift479

theorem OMA.solution : type_of% @OMA.S_mo_479717.main := by
  refine ⟨?_, ?_, ex3, ex4⟩
  · intro R J n
    refine ⟨?_, ?_, congAct, ?_, ?_, ?_, ?_, ?_⟩
    · intro A
      apply inj
      rw [lieActMat, fa, fm, show f (lieZero J n).mat = 0 from rfl, zero_mul, add_zero]
    · intro m l A
      apply inj
      simp only [lieActMat, lieAdd, fa, fm]
      rw [mul_add, ← mul_assoc, (dm m).kill (dm l), zero_mul, add_mul]
      abel
    · intro m A
      obtain ⟨y, hy, hy'⟩ := liftInv A _ ((dm m).kill (dm m))
      let Z : Mat R n := fun i j => y i j
      refine ⟨Z, ?_, ?_⟩ <;> apply inj <;>
        simp only [lieActMat, fm, fa, fi]
      · exact hy
      · exact hy'
    · exact fun A m => da A m
    · intro A B m h
      have hd : D J (f A.mat - f B.mat) := h
      have h₁ := hd.kill (dm m)
      have h₂ := (da A m).kill hd
      rw [sub_mul, sub_eq_zero] at h₁
      rw [mul_sub, sub_eq_zero] at h₂
      apply inj
      apply cancel B
      rw [← h₂, intertwine, intertwine, h₁]
    · intro A B m C h
      apply inj
      apply cancel C
      rw [intertwine, h, fm, fm, fm, ← mul_assoc _ (f A.mat) (f B.mat),
        mul_assoc _ (f A.inv), im, mul_one, mul_assoc, mul_assoc, intertwine]
    · intro E h A B m l
      dsimp only
      rw [h _ _ _ _ (congAct m A.mat) (congAct l B.mat)]
      apply inj
      simp only [fa, fm, lieActMat]
      exact pert A (f B.mat) m l (E A.mat B.mat)
  · intro R J p hp hc
    refine ⟨?_, ?_, ?_⟩
    · intro m x hx
      cases p with
      | zero => omega
      | succ k =>
        unfold IsAlphaP at *
        rw [expansion, hx, hc]
        change (0 : R.Carrier) + 0 * rpow R x k * m.valT = 0
        simp
    · intro m l x
      change x + l.valT + m.valT = x + (m.valT + l.valT)
      abel
    · intro m l x y
      change x + m.valT + (y + l.valT) = x + y + (m.valT + l.valT)
      abel
