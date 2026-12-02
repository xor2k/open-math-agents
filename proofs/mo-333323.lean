import OMAStatements.S_mo_333323
import Mathlib

open MvPolynomial

private lemma mem_R_coeff_invariant {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ OMA.S_mo_333323.R) :
    ∀ m ∈ p.support, m 0 + m 1 = 0 ∨ (4 ≤ m 0 + m 1 ∧ ¬ (m 0 = 2 ∧ m 1 = 2)) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · have h : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (4 • Finsupp.single 0 1) 1 := by
        simp [X, monomial_pow]
      rw [h]
      intro m hm
      rw [support_monomial] at hm
      split_ifs at hm <;> simp_all
    · have h : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) =
          monomial (3 • Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
        simp [X, monomial_pow, monomial_mul]
      rw [h]
      intro m hm
      rw [support_monomial] at hm
      split_ifs at hm <;> simp_all
    · have h : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) =
          monomial (Finsupp.single 0 1 + 3 • Finsupp.single 1 1) 1 := by
        simp [X, monomial_pow, monomial_mul]
      rw [h]
      intro m hm
      rw [support_monomial] at hm
      split_ifs at hm <;> simp_all
    · have h : (X 1 ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (4 • Finsupp.single 1 1) 1 := by
        simp [X, monomial_pow]
      rw [h]
      intro m hm
      rw [support_monomial] at hm
      split_ifs at hm <;> simp_all
  | algebraMap r =>
    intro m hm
    rw [algebraMap_eq, C_apply, support_monomial] at hm
    split_ifs at hm <;> simp_all
  | add x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_union.mp (support_add hm) with hm' | hm'
    · exact hx m hm'
    · exact hy m hm'
  | mul x y _ _ hx hy =>
    intro m hm
    rcases Finset.mem_add.mp (support_mul x y hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    rcases hx m₁ hm₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases hy m₂ hm₂ with h₂ | ⟨h₂, h₂'⟩
    · left; simp only [Finsupp.coe_add, Pi.add_apply]; omega
    · right; simp only [Finsupp.coe_add, Pi.add_apply]; omega
    · right; simp only [Finsupp.coe_add, Pi.add_apply]; omega
    · right; simp only [Finsupp.coe_add, Pi.add_apply]; omega

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, ?_, ?_, ?_⟩
  · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) 2
  · rintro ⟨h, hh, h_eq⟩
    have hmul : (X 0 : MvPolynomial (Fin 2) ℂ) ^ 4 * h =
        X 0 ^ 4 * (X 0 ^ 2 * X 1 ^ 2) := by
      rw [← h_eq]
      ring
    have hx4 : (X 0 : MvPolynomial (Fin 2) ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 (X_ne_zero 0)
    have hh_eq : h = X 0 ^ 2 * X 1 ^ 2 := mul_left_cancel₀ hx4 hmul
    have hmem : 2 • Finsupp.single 0 1 + 2 • Finsupp.single 1 1 ∈ h.support := by
      rw [hh_eq]
      have hmon : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
          monomial (2 • Finsupp.single 0 1 + 2 • Finsupp.single 1 1) 1 := by
        simp [X, monomial_pow, monomial_mul]
      rw [hmon, support_monomial]
      simp
    have hinv := mem_R_coeff_invariant hh _ hmem
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hinv
    omega
  · refine ⟨(X 0 * X 1 ^ 3) ^ 2, ?_, ?_⟩
    · exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) 2
    · ring
