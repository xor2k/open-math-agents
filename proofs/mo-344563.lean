import OMAStatements.S_mo_344563

open OMA.S_mo_344563
open Polynomial

namespace Mo344563

lemma coeff_one_mul (p q : P) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = { (0, 1), (1, 0) } := by decide
  rw [h]
  simp

noncomputable def coeffZero : Subalgebra ℂ P where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by simp [coeff_one]
  add_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    change (p + q).coeff 1 = 0
    simp [hp, hq]
  mul_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    change (p * q).coeff 1 = 0
    simp [coeff_one_mul, hp, hq]
  algebraMap_mem' := by
    intro a
    change (C a).coeff 1 = 0
    simp

lemma pow_mem_of_two_three (A : Subalgebra ℂ P) (h2 : (X : P)^2 ∈ A)
    (h3 : (X : P)^3 ∈ A) (n : ℕ) (hn : 2 ≤ n) : (X : P)^n ∈ A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n = 2
    · simpa [hn2] using h2
    by_cases hn3 : n = 3
    · simpa [hn3] using h3
    have he : n - 2 + 2 = n := by omega
    rw [← he, pow_add]
    exact A.mul_mem (ih (n - 2) (by omega) (by omega)) h2

lemma remove_coeff_one (A : Subalgebra ℂ P) (h2 : (X : P)^2 ∈ A)
    (h3 : (X : P)^3 ∈ A) (p : P) : p - C (p.coeff 1) * X ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [coeff_add, map_add, add_mul, add_sub_add_comm]
    exact A.add_mem hp hq
  | monomial n a =>
    by_cases hn : n = 1
    · subst n
      simp [← C_mul_X_pow_eq_monomial]
    · rw [coeff_monomial, if_neg hn, map_zero, zero_mul, sub_zero, ← C_mul_X_pow_eq_monomial]
      by_cases h0 : n = 0
      · subst n
        simpa using A.algebraMap_mem a
      · exact A.mul_mem (A.algebraMap_mem a) (pow_mem_of_two_three A h2 h3 n (by omega))

lemma cuspRing : imageRing ((X : P)^2) (X^4) (X^3) = coeffZero := by
  let A := imageRing ((X : P)^2) (X^4) (X^3)
  have h2 : (X : P)^2 ∈ A := Algebra.subset_adjoin (by simp)
  have h3 : (X : P)^3 ∈ A := Algebra.subset_adjoin (by simp)
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      change ((X : P) ^ _).coeff 1 = 0 <;> simp [coeff_X_pow]
  · intro p hp
    change p.coeff 1 = 0 at hp
    simpa [hp] using remove_coeff_one A h2 h3 p

lemma integral_from_square (A : Subalgebra ℂ P) (h2 : (X : P)^2 ∈ A) (p : P) :
    IsIntegral A p := by
  have hX : IsIntegral A (X : P) := by
    let a : A := ⟨X ^ 2, h2⟩
    refine ⟨X ^ 2 - C a, ?_, ?_⟩
    · have h : (2 : ℕ) ≠ 0 := by decide
      exact monic_X_pow_sub_C a h
    · simp [a]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have ha : IsIntegral A (C a : P) := by
      change IsIntegral A (algebraMap A P ⟨C a, A.algebraMap_mem a⟩)
      exact isIntegral_algebraMap
    exact ha.mul (hX.pow n)

lemma normalized_cusp : normalized coeffZero := by
  refine ⟨inferInstance, integral_from_square coeffZero ?_, ?_⟩
  · change ((X : P)^2).coeff 1 = 0
    simp [coeff_X_pow]
  · intro p
    have h0 : ((X : P)^2).coeff 0 = 0 := by simp [coeff_X_pow]
    have h1 : ((X : P)^2).coeff 1 = 0 := by simp [coeff_X_pow]
    refine ⟨X^2, h1, pow_ne_zero _ X_ne_zero, ?_⟩
    change ((X : P)^2 * p).coeff 1 = 0
    simp [coeff_one_mul, h0, h1]

lemma delta_cusp : delta coeffZero = 1 := by
  let f : P →ₗ[ℂ] ℂ := Polynomial.lcoeff ℂ 1
  have hk : f.ker = coeffZero.toSubmodule := by
    ext p
    rfl
  have hf : Function.Surjective f := by
    intro a
    refine ⟨C a * X, ?_⟩
    change (C a * X).coeff 1 = a
    simp
  unfold delta
  rw [← hk]
  simpa using (LinearMap.quotKerEquivOfSurjective f hf).finrank_eq

lemma smoothRing : imageRing (X : P) 0 0 = ⊤ := by
  let A := imageRing (X : P) 0 0
  have hX : (X : P) ∈ A := Algebra.subset_adjoin (by simp)
  apply top_unique
  intro p hp
  clear hp
  change p ∈ A
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact A.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact A.mul_mem (A.algebraMap_mem a) (A.pow_mem hX n)

lemma normalized_top : normalized (⊤ : Subalgebra ℂ P) := by
  refine ⟨inferInstance, integral_from_square _ (by simp), ?_⟩
  intro p
  exact ⟨1, by simp, one_ne_zero, by simp⟩

lemma delta_top : delta (⊤ : Subalgebra ℂ P) = 0 := by
  unfold delta
  change Module.finrank ℂ (P ⧸ (⊤ : Submodule ℂ P)) = 0
  exact Module.finrank_zero_of_subsingleton

end Mo344563

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  refine ⟨X, 0, 0, X^2, X^4, X^3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [arc]
  · simp [arc]
    ring
  · rw [Mo344563.smoothRing]
    exact Mo344563.normalized_top
  · rw [Mo344563.cuspRing]
    exact Mo344563.normalized_cusp
  · rw [Mo344563.smoothRing]
    exact Mo344563.delta_top
  · rw [Mo344563.cuspRing]
    exact Mo344563.delta_cusp
