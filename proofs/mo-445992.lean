import OMAStatements.S_mo_445992
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_445992
open scoped Polynomial Kronecker

lemma euler_eq {ι : Type} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    eulerPoly F = F.charpoly.reverse := by
  rw [Matrix.reverse_charpoly]; rfl

lemma euler_conj {ι : Type} [Fintype ι] [DecidableEq ι] (P : (Matrix ι ι ℂ)ˣ)
    (F : Matrix ι ι ℂ) : eulerPoly (P.val * F * P.val⁻¹) = eulerPoly F := by
  rw [euler_eq, euler_eq, Matrix.charpoly_units_conj]

lemma euler_diag {ι : Type} [Fintype ι] [DecidableEq ι] (α : ι → ℂ) :
    eulerPoly (diagonal α) = satakePoly α := by
  have h : (1 - (Polynomial.X : ℂ[X]) • (diagonal α).map Polynomial.C)
      = diagonal (fun i => 1 - Polynomial.C (α i) * Polynomial.X) := by
    ext1 i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, diagonal_apply_eq, diagonal_apply_eq, mul_comm]
    · rw [Matrix.one_apply_ne hij, diagonal_apply_ne _ hij, diagonal_apply_ne _ hij,
        Polynomial.C_0, mul_zero, sub_zero]
  unfold eulerPoly satakePoly
  rw [h, det_diagonal]

lemma satake_roots {n : ℕ} (α : Fin n → ℂ) (h : ∀ i, α i ≠ 0) :
    (satakePoly α).roots = Multiset.map (fun a => a⁻¹) (Multiset.map α Finset.univ.val) := by
  have e : ∀ i, (1 - Polynomial.C (α i) * Polynomial.X : ℂ[X])
      = Polynomial.C (-α i) * (Polynomial.X - Polynomial.C (α i)⁻¹) := by
    intro i
    have : (Polynomial.C (α i) * Polynomial.C (α i)⁻¹ : ℂ[X]) = 1 := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ (h i), Polynomial.C_1]
    rw [Polynomial.C_neg]
    linear_combination -this
  have hr : ∀ i, (1 - Polynomial.C (α i) * Polynomial.X : ℂ[X]).roots = {(α i)⁻¹} := by
    intro i
    rw [e, Polynomial.roots_C_mul _ (neg_ne_zero.mpr (h i)), Polynomial.roots_X_sub_C]
  have hne : (∏ i, (1 - Polynomial.C (α i) * Polynomial.X) : ℂ[X]) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [e]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (h i)))
      (Polynomial.X_sub_C_ne_zero _)
  unfold satakePoly
  rw [Polynomial.roots_prod _ _ hne]
  simp only [hr, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]

end OMA_Helpers

open Matrix OMA.S_mo_445992 OMA_Helpers in
open scoped Polynomial Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_445992.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n P α
    rw [euler_conj, euler_diag]
  · intro n m P Q α β
    have hP : P.val * P.val⁻¹ = 1 := by rw [← Matrix.coe_units_inv]; exact P.mul_inv
    have hP' : P.val⁻¹ * P.val = 1 := by rw [← Matrix.coe_units_inv]; exact P.inv_mul
    have hQ : Q.val * Q.val⁻¹ = 1 := by rw [← Matrix.coe_units_inv]; exact Q.mul_inv
    have hQ' : Q.val⁻¹ * Q.val = 1 := by rw [← Matrix.coe_units_inv]; exact Q.inv_mul
    let U : (Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)ˣ :=
      ⟨P.val ⊗ₖ Q.val, P.val⁻¹ ⊗ₖ Q.val⁻¹,
        by rw [← mul_kronecker_mul, hP, hQ, one_kronecker_one],
        by rw [← mul_kronecker_mul, hP', hQ', one_kronecker_one]⟩
    have hU : U.val⁻¹ = P.val⁻¹ ⊗ₖ Q.val⁻¹ := (Matrix.coe_units_inv U).symm
    have key : (P.val * diagonal α * P.val⁻¹) ⊗ₖ (Q.val * diagonal β * Q.val⁻¹)
        = U.val * diagonal (fun p : Fin n × Fin m => α p.1 * β p.2) * U.val⁻¹ := by
      rw [hU, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    rw [key, euler_conj, euler_diag]
    unfold satakePoly
    rw [Fintype.prod_prod_type]
  · intro n m A B E
    rw [euler_eq, euler_eq, euler_eq, Matrix.charpoly_fromBlocks_zero₂₁,
      Polynomial.reverse_mul_of_domain]
  · intro n P α h
    have hP : P.val * P.val⁻¹ = 1 := by rw [← Matrix.coe_units_inv]; exact P.mul_inv
    have hP' : P.val⁻¹ * P.val = 1 := by rw [← Matrix.coe_units_inv]; exact P.inv_mul
    have key : (P.val * diagonal α * P.val⁻¹)⁻¹
        = P.val * diagonal (fun i => (α i)⁻¹) * P.val⁻¹ := by
      apply Matrix.inv_eq_right_inv
      have hd : diagonal α * diagonal (fun i => (α i)⁻¹) = 1 := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        exact mul_inv_cancel₀ (h i)
      calc _ = P.val * diagonal α * (P.val⁻¹ * P.val) * diagonal (fun i => (α i)⁻¹) * P.val⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hP', Matrix.mul_one, Matrix.mul_assoc P.val, hd, Matrix.mul_one, hP]
    rw [key, euler_eq, Matrix.charpoly_transpose, ← euler_eq, euler_conj, euler_diag]
  · intro n α β hα hβ
    constructor
    · intro h
      have := congrArg Polynomial.roots h
      rw [satake_roots α hα, satake_roots β hβ] at this
      exact Multiset.map_injective inv_injective this
    · intro h
      have := congrArg (fun s => (Multiset.map
        (fun a : ℂ => (1 - Polynomial.C a * Polynomial.X : ℂ[X])) s).prod) h
      simp only [Multiset.map_map] at this
      exact this
