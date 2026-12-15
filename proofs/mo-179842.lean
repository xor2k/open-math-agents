import OMAStatements.S_mo_179842
import Mathlib

open OMA.S_mo_179842

namespace UpProof

variable {K : Type*} [Field K]

lemma assoc (A B C : Fin 2 → Fin 2 → K) :
    matMul A (matMul B C) = matMul (matMul A B) C := by
  funext i j
  simp only [matMul]
  ring

lemma leftId (A : Fin 2 → Fin 2 → K) : matMul matId A = A := by
  funext i j
  fin_cases i <;> simp [matMul, matId]

lemma column (a x y d : K) (h : (a + a) * x + y = x * d)
    (g : -(a * a * x) = y * d) : a * x + y = 0 := by
  apply sq_eq_zero_iff.mp
  linear_combination y * h - x * g

lemma repeated (a : K) : ¬ IsDiagOver (upMatrix (a + a) (a * a)) := by
  rintro ⟨P, Q, d, e, hp, _, hd⟩
  have H := congrArg (matMul P) hd
  rw [assoc, hp, leftId] at H
  have h (i j : Fin 2) := congrFun (congrFun H i) j
  have u := h 0 0
  have v := h 1 0
  have w := h 0 1
  have z := h 1 1
  simp [matMul, upMatrix, matDiag] at u v w z
  have c := column a (P 0 0) (P 1 0) d u v
  have f := column a (P 0 1) (P 1 1) e w z
  have r := congrFun (congrFun hp 0) 1
  have s := congrFun (congrFun hp 1) 1
  simp [matMul, matId] at r s
  apply one_ne_zero (α := K)
  linear_combination Q 0 1 * c + Q 1 1 * f - a * r - s

lemma distinct (a b : K) (hab : a ≠ b) :
    IsDiagOver (upMatrix (a + b) (a * b)) := by
  have hn := sub_ne_zero.mpr hab
  let P : Fin 2 → Fin 2 → K := fun i j =>
    if i = 0 then 1 else if j = 0 then -b else -a
  let Q : Fin 2 → Fin 2 → K := fun i j =>
    (if i = 0 then (if j = 0 then a else 1)
     else (if j = 0 then -b else -1)) / (a - b)
  refine ⟨P, Q, a, b, ?_, ?_, ?_⟩ <;>
    funext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matMul, matId, matDiag, upMatrix, P, Q] <;>
    field_simp <;> ring

lemma arithmetic (p m : ℕ) (a : ℤ) (hp : IsPrimeNat p) (hm : 1 ≤ m) :
    a * a ≠ 4 * ((p ^ (2 * m - 1) : ℕ) : ℤ) := by
  intro h
  have pr : p.Prime := Nat.prime_def.mpr hp
  have he : a.natAbs ^ 2 = 2 ^ 2 * p ^ (2 * m - 1) := by
    have t := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, pow_two] using t
  have t := congrArg (fun n : ℕ => n.factorization p) he
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ pr.ne_zero),
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at t
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    pr.factorization_self, mul_one] at t
  omega

end UpProof

open UpProof

theorem OMA.solution : type_of% @OMA.S_mo_179842.main := by
  refine ⟨?_, ?_, arithmetic, ?_⟩
  · intro K inst a c α β ha hc
    subst a
    subst c
    constructor
    · intro h eq
      subst β
      exact repeated α h
    · exact distinct α β
  · intro K inst a
    constructor
    · intro h
      have t := congrFun (congrFun h 0) 1
      simp [upMatrix, matDiag] at t
    · funext i j
      fin_cases i <;> fin_cases j <;>
        simp [matMul, upMatrix, matDiag] <;> ring
  · intro K inst p m
    rw [two_mul, pow_add]
    exact repeated _
