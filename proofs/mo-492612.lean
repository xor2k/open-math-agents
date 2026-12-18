import OMAStatements.S_mo_492612
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

open OMA.S_mo_492612
namespace CartanProof

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma cn (D : CartanDatum ι) : D.C * nakayama D = D.C.transpose := by
  rw [nakayama, ← Matrix.mul_assoc, D.mul_inv, Matrix.one_mul]

lemma equivCY (D : CartanDatum ι) (n l : ℕ) (σ : Equiv.Perm ι) :
    IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ := by
  have aux (k : ℕ) : tauN n D ^ k * D.C.transpose =
      (-1 : ℤ) ^ (n*k) • (D.C * nakayama D ^ (k+1)) := by
    induction k with
    | zero => simp [cn]
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, tauN, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc D.Cinv, D.inv_mul,
        Matrix.one_mul, Nat.mul_succ, pow_add (-1 : ℤ), mul_comm ((-1 : ℤ)^n),
        pow_succ' (nakayama D) (k+1), ← Matrix.mul_assoc D.C, cn]
  unfold IsNHomogeneous IsTwistedFracCY
  rw [aux, ← Matrix.mul_smul]
  have cancel (M : Matrix ι ι ℤ) :
      (-1 : ℤ)^(n*l) • ((-1 : ℤ)^(n*l) • M) = M := by
    rw [smul_smul, ← mul_pow]
    simp
  constructor
  · intro he
    have hh := congrArg (fun M => D.Cinv * M) he
    simp only [← Matrix.mul_assoc, D.inv_mul, Matrix.one_mul] at hh
    rw [← hh, cancel]
  · intro he
    rw [he, cancel]

lemma impossible (D : CartanDatum ι) (p : ℕ) (hp : 0 < p)
    (period : (-nakayama D)^p = 1)
    (entry : ∀ i : Fin p, ∃ j k, ((-nakayama D)^i.val) j k = 1)
    (l : ℕ) (σ : Equiv.Perm ι) : ¬ IsNHomogeneous D 1 l σ := by
  intro he
  have hn := (equivCY D 1 l σ).mp he
  unfold IsTwistedFracCY at hn
  rw [one_mul] at hn
  have eq : (-nakayama D)^(l+1) = -permMatrix σ := by
    rw [← neg_one_smul ℤ (nakayama D), smul_pow, hn, smul_smul,
      pow_succ', mul_assoc, ← mul_pow]
    simp
  obtain ⟨j,k,hjk⟩ := entry ⟨(l+1)%p, Nat.mod_lt _ hp⟩
  change ((-nakayama D)^((l+1)%p)) j k = 1 at hjk
  rw [← Nat.mod_add_div (l+1) p, pow_add, pow_mul, period, one_pow, mul_one] at eq
  rw [eq, Matrix.neg_apply, permMatrix, Matrix.of_apply] at hjk
  split at hjk <;> contradiction

omit [DecidableEq ι] [DecidableEq κ] in
lemma km (A B : Matrix ι ι ℤ) (X Y : Matrix κ κ ℤ) :
    kron A X * kron B Y = kron (A * B) (X * Y) :=
  (Matrix.mul_kronecker_mul A B X Y).symm

lemma kp (A : Matrix ι ι ℤ) (X : Matrix κ κ ℤ) (k : ℕ) :
    kron A X ^ k = kron (A^k) (X^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact Matrix.one_kronecker_one.symm
  | succ k ih => rw [pow_succ, ih, km, pow_succ, pow_succ]

def tensor (A : CartanDatum ι) (B : CartanDatum κ) : CartanDatum (ι × κ) where
  C := kron A.C B.C
  Cinv := kron A.Cinv B.Cinv
  mul_inv := by rw [km, A.mul_inv, B.mul_inv]; exact Matrix.one_kronecker_one
  inv_mul := by rw [km, A.inv_mul, B.inv_mul]; exact Matrix.one_kronecker_one

lemma tn (A : CartanDatum ι) (B : CartanDatum κ) :
    nakayama (tensor A B) = kron (nakayama A) (nakayama B) :=
  km A.Cinv A.C.transpose B.Cinv B.C.transpose

lemma combine (A : CartanDatum ι) (B : CartanDatum κ)
    (n m l : ℕ) (s : Equiv.Perm ι) (t : Equiv.Perm κ)
    (ha : IsNHomogeneous A n l s) (hb : IsNHomogeneous B m l t) :
    IsNHomogeneous (tensor A B) (n+m) l (Equiv.prodCongr s t) := by
  rw [equivCY, IsTwistedFracCY] at ha hb ⊢
  rw [tn, kp, ha, hb, add_mul, pow_add]
  ext ⟨i,j⟩ ⟨k,r⟩
  simp [kron, permMatrix, Prod.mk.injEq, ite_and]
  split_ifs <;> simp

def a : CartanDatum (Fin 3) :=
  ⟨cartanA3Alt, !![1,0,0; -1,1,-1; 0,0,1], by decide +kernel, by decide +kernel⟩

def b : CartanDatum (Fin 5) :=
  ⟨cartanA5Sym, !![1,0,0,0,0; -1,1,0,0,0; 0,-1,1,-1,0; 0,0,0,1,-1; 0,0,0,0,1],
    by decide +kernel, by decide +kernel⟩

def d : CartanDatum (Fin 4) :=
  ⟨cartanD4Star, !![1,0,0,0; 0,1,0,0; 0,0,1,0; -1,-1,-1,1],
    by decide +kernel, by decide +kernel⟩

def e : CartanDatum (Fin 6) :=
  ⟨cartanCan2222, !![1,0,0,0,0,0; -1,1,0,0,0,0; -1,0,1,0,0,0; -1,0,0,1,0,0;
    -1,0,0,0,1,0; 2,-1,-1,-1,-1,1], by decide +kernel, by decide +kernel⟩

def f : CartanDatum (Fin 2) :=
  ⟨cartanA2, !![1,0; -1,1], by decide +kernel, by decide +kernel⟩

def g : CartanDatum (Fin 3) :=
  ⟨cartanA3Lin, !![1,0,0; -1,1,0; 0,-1,1], by decide +kernel, by decide +kernel⟩

def h : CartanDatum (Fin 4) :=
  ⟨cartanA4Alt, !![1,0,0,0; -1,1,-1,0; 0,0,1,0; 0,0,-1,1],
    by decide +kernel, by decide +kernel⟩

lemma ha : IsNHomogeneous a 1 1 (Equiv.swap 0 2) := by
  unfold IsNHomogeneous
  decide +kernel

lemma hd : IsNHomogeneous d 1 2 (Equiv.refl _) := by
  unfold IsNHomogeneous
  decide +kernel

end CartanProof
open CartanProof

theorem OMA.solution : type_of% @OMA.S_mo_492612.main := by
  refine ⟨fun _ _ _ D n l s => ⟨cn D, equivCY D n l s⟩,
    fun _ _ _ _ _ _ A B => ⟨tensor A B, rfl, rfl, tn A B, combine A B⟩, ?_,
    ⟨⟨a, _, rfl, ha, ?_⟩,
     ⟨b, (Equiv.swap 0 4).trans (Equiv.swap 1 3), rfl, ?_, ?_⟩,
     ⟨d, rfl, hd, ?_⟩, ⟨e, rfl, ?_, ?_⟩⟩,
    ⟨⟨f, rfl, impossible f 3 (by decide) (by decide +kernel) ?_⟩,
     ⟨g, rfl, impossible g 4 (by decide) (by decide +kernel) ?_⟩,
     ⟨h, rfl, impossible h 5 (by decide) (by decide +kernel) ?_⟩⟩⟩
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨⟨Fin 3, inferInstance, inferInstance, a, _, by simp, ha⟩,
        ⟨Fin 4, inferInstance, inferInstance, d, by simp, hd⟩⟩
    | succ n _ ih =>
      obtain ⟨⟨I, fi, di, A, s, ca, hA⟩, ⟨J, fj, dj, B, cb, hB⟩⟩ := ih
      exact ⟨⟨I × Fin 3, inferInstance, inferInstance, tensor A a, _,
        by simp [Fintype.card_prod, ca, pow_succ], combine A a n 1 1 s _ hA ha⟩,
        ⟨J × Fin 4, inferInstance, inferInstance, tensor B d,
        by simp [Fintype.card_prod, cb, pow_succ], combine B d n 1 2 _ _ hB hd⟩⟩
  · unfold IsNoProjInj
    decide +kernel
  · unfold IsNHomogeneous
    decide +kernel
  · unfold IsNoProjInj
    decide +kernel
  · unfold IsNoProjInj
    decide +kernel
  · unfold IsNHomogeneous
    decide +kernel
  · unfold IsNoProjInj
    decide +kernel
  · intro i
    fin_cases i
    · exact ⟨0,0,by decide +kernel⟩
    · exact ⟨1,0,by decide +kernel⟩
    · exact ⟨0,1,by decide +kernel⟩
  · intro i
    fin_cases i
    · exact ⟨0,0,by decide +kernel⟩
    · exact ⟨1,0,by decide +kernel⟩
    · exact ⟨0,2,by decide +kernel⟩
    · exact ⟨0,1,by decide +kernel⟩
  · intro i
    fin_cases i
    · exact ⟨0,0,by decide +kernel⟩
    · exact ⟨1,0,by decide +kernel⟩
    · exact ⟨1,2,by decide +kernel⟩
    · exact ⟨0,3,by decide +kernel⟩
    · exact ⟨0,1,by decide +kernel⟩
