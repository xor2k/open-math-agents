import OMAStatements.S_arxiv_2212_10781
import Mathlib

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10781.main := by
  intro tail htail
  have key : OMA.S_arxiv_2212_10781.pairedMass tail = T (-1) * tail - T (-3) * tail := by
    unfold OMA.S_arxiv_2212_10781.pairedMass
    have h1 : (T (-1) * T 1 : LaurentPolynomial ℤ) = 1 := by
      rw [← T_add]; simp
    have h3 : (T (-3) : LaurentPolynomial ℤ) = T (-1) ^ 3 := by
      rw [T_pow]; norm_num
    rw [h3]
    linear_combination (-(T 1 : LaurentPolynomial ℤ) * tail + 2 * T (-1) * tail) * h1
  rw [key]
  unfold LaurentPolynomial.degree at *
  apply Finset.max_le
  intro n hn
  by_contra hlt
  have hz : ∀ k : ℤ, 1 < k → tail.coeff k = 0 := by
    intro k hk
    by_contra hm
    have := (Finset.le_max (Finsupp.mem_support_iff.mpr hm)).trans htail
    have : k ≤ 1 := by exact_mod_cast this
    omega
  have hn0 : 0 < n := by
    by_contra h
    exact hlt (by exact_mod_cast not_lt.mp h)
  have a1 : (T (-1) * tail).coeff n = 0 := by
    unfold T
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n + 1) (by intros; omega),
      hz _ (by omega), mul_zero]
  have a3 : (T (-3) * tail).coeff n = 0 := by
    unfold T
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n + 3) (by intros; omega),
      hz _ (by omega), mul_zero]
  rw [Finsupp.mem_support_iff] at hn
  apply hn
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, a1, a3, sub_zero]
