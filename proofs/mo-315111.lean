import OMAStatements.S_mo_315111
import Mathlib.Algebra.Order.Ring.Int

namespace OMA.S_mo_315111.Sol

private lemma part1 :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      kunnethProduct m n = (m * n, 0, 0) ∧
      2 * eulerChar (kunnethProduct m n) = productSelfInter m n ∧
      ((kunnethProduct m n).1 = 1 ↔ m = 1 ∧ n = 1) ∧
      (productSelfInter m n = 2 ↔ m = 1 ∧ n = 1)) ∧
    (kunnethProduct 1 1 = (1, 0, 0) ∧ productSelfInter 1 1 = 2) := by
  refine ⟨fun m n _ _ => ?_, ⟨rfl, rfl⟩⟩
  have hk : kunnethProduct m n = (m * n, 0, 0) := by
    simp [kunnethProduct, ellipticCohom]
  have hp : productSelfInter m n = 2 * ((m * n : ℕ) : ℤ) := by
    simp [productSelfInter, mul_assoc]
  have hone : m * n = 1 ↔ m = 1 ∧ n = 1 := by
    constructor
    · intro h
      exact ⟨Nat.eq_one_of_dvd_one ⟨n, h.symm⟩,
        Nat.eq_one_of_dvd_one ⟨m, h.symm.trans (Nat.mul_comm m n)⟩⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hk]
  refine ⟨rfl, ?_, hone, ?_⟩
  · simp [eulerChar, hp]
  · rw [hp, show 2 * ((m * n : ℕ) : ℤ) = 2 ↔ m * n = 1 by omega,
      hone]

private lemma pullback_eval (g : Mat2) (H : Herm2) (x y : ZSqrtNeg5) :
    hermEval (hermPullback g H) x y = hermEval H (matAct g x y).1 (matAct g x y).2 := by
  simp only [hermEval, hermPullback, matAct, zAdd, zMul, zConj, zNorm]
  ring

private lemma pullback_det (g : Mat2) (H : Herm2) :
    hermDet (hermPullback g H) = zNorm (matDet g) * hermDet H := by
  simp only [hermDet, hermPullback, matDet, hermEval, zAdd, zNeg, zMul, zConj, zNorm]
  ring

private lemma two_mul_irred (x₁ x₂ y₁ y₂ : ℤ) :
    2 * hermEval irredPol ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ =
      (2 * x₁ - 5 * y₂) ^ 2 + 5 * y₂ ^ 2 + 5 * (2 * x₂ + y₁) ^ 2 + y₁ ^ 2 := by
  simp only [hermEval, irredPol, zMul, zConj, zNorm]
  ring

private lemma irred_ne_one (x y : ZSqrtNeg5) : hermEval irredPol x y ≠ 1 := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  intro h
  have hs := two_mul_irred x₁ x₂ y₁ y₂
  rw [h] at hs
  have h₁ := sq_nonneg (2 * x₁ - 5 * y₂)
  have h₂ := sq_nonneg y₂
  have h₃ := sq_nonneg (2 * x₂ + y₁)
  have h₄ := sq_nonneg y₁
  have hy₂ : y₂ = 0 := sq_eq_zero_iff.mp (by omega)
  have hz : 2 * x₂ + y₁ = 0 := sq_eq_zero_iff.mp (by omega)
  have hy₁ : y₁ = -2 * x₂ := by omega
  rw [hy₂, hy₁] at hs
  ring_nf at hs
  omega

private lemma prod_nonneg (x y : ZSqrtNeg5) :
    0 ≤ hermEval prodPol x y ∧
      (hermEval prodPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  have he : hermEval prodPol ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ =
      x₁ ^ 2 + 5 * x₂ ^ 2 + y₁ ^ 2 + 5 * y₂ ^ 2 := by
    simp [hermEval, prodPol, zMul, zConj, zNorm, add_assoc]
  have h₁ := sq_nonneg x₁
  have h₂ := sq_nonneg x₂
  have h₃ := sq_nonneg y₁
  have h₄ := sq_nonneg y₂
  rw [he]
  refine ⟨by omega, ?_⟩
  simp only [ZSqrtNeg5.mk.injEq]
  constructor
  · intro h
    exact ⟨⟨sq_eq_zero_iff.mp (by omega), sq_eq_zero_iff.mp (by omega)⟩,
      ⟨sq_eq_zero_iff.mp (by omega), sq_eq_zero_iff.mp (by omega)⟩⟩
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl

private lemma irred_nonneg (x y : ZSqrtNeg5) :
    0 ≤ hermEval irredPol x y ∧
      (hermEval irredPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩) := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  have hs := two_mul_irred x₁ x₂ y₁ y₂
  have h₁ := sq_nonneg (2 * x₁ - 5 * y₂)
  have h₂ := sq_nonneg y₂
  have h₃ := sq_nonneg (2 * x₂ + y₁)
  have h₄ := sq_nonneg y₁
  refine ⟨by omega, ?_⟩
  simp only [ZSqrtNeg5.mk.injEq]
  constructor
  · intro h
    have hy₁ : y₁ = 0 := sq_eq_zero_iff.mp (by omega)
    have hy₂ : y₂ = 0 := sq_eq_zero_iff.mp (by omega)
    have hx₁ : 2 * x₁ - 5 * y₂ = 0 := sq_eq_zero_iff.mp (by omega)
    have hx₂ : 2 * x₂ + y₁ = 0 := sq_eq_zero_iff.mp (by omega)
    exact ⟨⟨by omega, by omega⟩, ⟨hy₁, hy₂⟩⟩
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl

private lemma prod_rep_one : hermEval prodPol ⟨1, 0⟩ ⟨0, 0⟩ = 1 := rfl

private lemma no_pullback : ¬ ∃ g : Mat2, hermPullback g irredPol = prodPol := by
  rintro ⟨g, hg⟩
  have h := pullback_eval g irredPol ⟨1, 0⟩ ⟨0, 0⟩
  rw [hg, prod_rep_one] at h
  exact irred_ne_one _ _ h.symm

end OMA.S_mo_315111.Sol

open OMA.S_mo_315111.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_315111.main :=
  ⟨part1, ⟨pullback_eval, pullback_det⟩,
    rfl, prod_nonneg, prod_rep_one, rfl, irred_nonneg, irred_ne_one, no_pullback⟩
