import OMAStatements.S_mo_499101
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_499101

namespace PentaProof

variable {R : Type*} [CommRing R]

private theorem det_eq (M : Fin 4 → Fin 4 → R) : det4 M = (Matrix.of M).det := by
  have hcol (j : Fin 4) (k : Fin 3) : j.succAbove k = minorIdx j k := by
    fin_cases j <;> fin_cases k <;> rfl
  have hrow (k : Fin 3) : k.succ = minorIdx 0 k := by
    fin_cases k <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, hrow, hcol]
  simp (disch := decide) [Fin.coe_ofNat_eq_mod, det4, cofactor4, det3, minorIdx]
  ring

private theorem mul_eq (A B : Fin 4 → Fin 4 → R) :
    Matrix.of (mul4 A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [mul4, Matrix.mul_apply, Fin.sum_univ_four, add_assoc]

private theorem hess_det (lam : Fin 5 → R) (x : Fin 4 → R) :
    det4 (sylvesterHessian lam x) = sylvesterHessianPoly lam x := by
  simp (disch := decide) [Fin.ext_iff, Fin.coe_ofNat_eq_mod, det4, cofactor4,
    det3, minorIdx, sylvesterHessian, sylvesterHessianPoly, pentaForm]
  ring

private theorem adj_mul (A : Fin 4 → Fin 4 → R) (i j : Fin 4) :
    mul4 A (adj4 A) i j = if i = j then det4 A else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fin.ext_iff, Fin.coe_ofNat_eq_mod, mul4, adj4, det4, cofactor4, det3, minorIdx] <;> ring

private theorem adj_trace (A : Fin 4 → Fin 4 → R) (h : ∀ i j, A i j = A j i) :
    entrywiseSum4 A (adj4 A) = 4 * det4 A := by
  have trace_eq (B : Fin 4 → Fin 4 → R) :
      entrywiseSum4 A B = mul4 A B 0 0 + mul4 A B 1 1 + mul4 A B 2 2 + mul4 A B 3 3 := by
    simp only [entrywiseSum4, mul4, h 1 0, h 2 0, h 3 0, h 2 1, h 3 1, h 3 2]
    ring
  rw [trace_eq]
  simp [adj_mul]
  ring

private theorem fin5_cases (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  fin_cases k <;> decide

private theorem edge (lam : Fin 5 → R) (x : Fin 4 → R) (p q : Fin 5)
    (hpq : p < q) (hp : pentaForm x p = 0) (hq : pentaForm x q = 0) :
    det4 (sylvesterHessian lam x) = 0 := by
  rw [hess_det]
  rcases fin5_cases p with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases q with rfl | rfl | rfl | rfl | rfl <;>
    first | contradiction | simp [sylvesterHessianPoly, hp, hq]

private theorem vertex (lam : Fin 5 → R) (x : Fin 4 → R) (p q r : Fin 5)
    (hpq : p < q) (hqr : q < r)
    (hp : pentaForm x p = 0) (hq : pentaForm x q = 0) (hr : pentaForm x r = 0)
    (i : Fin 4) : hessianGrad lam x i = 0 := by
  rcases fin5_cases p with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases q with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
    first | contradiction | (fin_cases i <;> simp [hessianGrad, hp, hq, hr])

private theorem recovery {K : Type*} [Field K] (h6 : (6 : K) ≠ 0)
    (lam : Fin 5 → K) (k : Fin 5) : recoverLam (sylvesterCubic lam) k = lam k := by
  have h :
      (sylvesterCubic lam (stdBasis 0) + sylvesterCubic lam (stdBasis 1) -
        sylvesterCubic lam (fun j => if j = 0 ∨ j = 1 then 1 else 0)) / 6 = lam 4 := by
    apply (div_eq_iff h6).2
    simp (disch := decide) [sylvesterCubic, pentaForm, stdBasis, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    ring
  fin_cases k <;>
    simp only [recoverLam] <;> rw [h] <;>
    simp (disch := decide) [sylvesterCubic, pentaForm, stdBasis, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem quintic (u : Fin 5 → R) (t : R) :
    quinticResolvent u t = (t - u 0) * (t - u 1) * (t - u 2) * (t - u 3) * (t - u 4) := by
  unfold quinticResolvent
  ring

private theorem quintic_swap (u : Fin 5 → R) (t : R) (a b : Fin 5) :
    quinticResolvent (fun k => if k = a then u b else if k = b then u a else u k) t =
      quinticResolvent u t := by
  rw [quintic, quintic]
  fin_cases a <;> fin_cases b <;>
    simp (disch := decide) [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

end PentaProof

open PentaProof in
theorem OMA.solution : type_of% @OMA.S_mo_499101.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ lam x
    exact ⟨hess_det lam x, adj_mul _, adj_trace _ (by
      intro i j
      by_cases h : i = j
      · subst j
        rfl
      · simp [sylvesterHessian, h, Ne.symm h])⟩
  · intro R _ lam x
    exact ⟨edge lam x, fun p q r hpq hqr hp hq hr =>
      ⟨edge lam x p q hpq hp hq, vertex lam x p q r hpq hqr hp hq hr⟩⟩
  · intro R _ P lam y
    constructor
    · change _ + -_ = 0
      exact add_neg_cancel _
    · have hP : Matrix.of (transpose4 P) = (Matrix.of P).transpose := rfl
      simp only [det_eq, mul_eq, hP, Matrix.det_mul, Matrix.det_transpose]
      ring
  · intro K _ h6 lam mu
    refine ⟨recovery h6 lam, fun h k => ?_⟩
    rw [← recovery h6 lam k, ← recovery h6 mu k, funext h]
  · intro R _ lam x t
    let u : Fin 5 → R := fun k => lam k * (pentaForm x k) ^ 3
    refine ⟨quintic u t, ?_, rfl, quintic_swap u t⟩
    change ∀ k, quinticResolvent u (u k) = 0
    intro k
    rw [quintic]
    fin_cases k <;> simp
