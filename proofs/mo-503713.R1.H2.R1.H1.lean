import OMAReductions.R_mo_503713_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of OMA.R_mo_503713_R1_H2_R1.H1: Lagrange degree-drop criterion.

Given 2n+1 distinct rational nodes t_i and values z_i whose n Euler-Lagrange
divided-difference sums vanish for 0 <= d < n, the Lagrange interpolant L of
degree at most 2n satisfies L.coeff (2n - d) = 0 inductively for d = 0..n-1,
forcing L.natDegree <= n.
-/

namespace OMA.P_mo_503713_R1_H2_R1_H1
open Polynomial Finset PretzelTriangular

private theorem coeff_top_eq_euler (n : ℕ) (t : Fin (2 * n + 1) → ℚ)
    (ht : Function.Injective t) (f : Polynomial ℚ) (hf : f.natDegree ≤ 2 * n) :
    f.coeff (2 * n) =
      ∑ i : Fin (2 * n + 1), f.eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
  have hdeg : f.degree < ((Finset.univ : Finset (Fin (2 * n + 1))).card : WithBot ℕ) := by
    by_cases h0 : f = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : f.natDegree < 2 * n + 1)
  have heq := Lagrange.eq_interpolate (s := Finset.univ) (v := t) (f := f) ht.injOn hdeg
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff (2 * n)) heq
  rw [coeff_interpolate_top n t (fun i => f.eval (t i)) ht] at hcoeff
  exact hcoeff

private theorem degree_drop_aux (n : ℕ) (t z : Fin (2 * n + 1) → ℚ)
    (ht : Function.Injective t)
    (hvan : ∀ d : ℕ, d < n →
      ∑ i : Fin (2 * n + 1), z i * (t i) ^ d / ∏ j ∈ Finset.univ.erase i, (t i - t j) = 0)
    (L : Polynomial ℚ) (hLdeg0 : L.natDegree ≤ 2 * n) (hLeval : ∀ i, L.eval (t i) = z i) :
    L.natDegree ≤ n := by
  have hdrop : ∀ k : ℕ, k ≤ n → L.natDegree ≤ 2 * n - k := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hLdeg0
    | succ k ih =>
      intro hk
      have hprev : L.natDegree ≤ 2 * n - k := ih (by omega)
      have hnd : (L * X ^ k).natDegree ≤ 2 * n := by
        calc
          (L * X ^ k).natDegree ≤ L.natDegree + (X ^ k : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_mul_le
          _ = L.natDegree + k := by rw [Polynomial.natDegree_X_pow]
          _ ≤ 2 * n := by omega
      have hcoeff : L.coeff (2 * n - k) = 0 := by
        have h1 := coeff_top_eq_euler n t ht (L * X ^ k) hnd
        rw [Polynomial.coeff_mul_X_pow', if_pos (by omega : k ≤ 2 * n)] at h1
        rw [h1]
        have h2 : ∑ i : Fin (2 * n + 1),
            (L * X ^ k).eval (t i) / ∏ j ∈ Finset.univ.erase i, (t i - t j) =
            ∑ i : Fin (2 * n + 1),
            z i * (t i) ^ k / ∏ j ∈ Finset.univ.erase i, (t i - t j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eval_mul, hLeval i, eval_pow, eval_X]
        rw [h2]
        exact hvan k (by omega)
      by_cases htop : L.natDegree = 2 * n - k
      · by_cases hL0 : L = 0
        · simp [hL0]
        · have hne : L.coeff (2 * n - k) ≠ 0 := by
            rw [← htop]
            exact Polynomial.leadingCoeff_ne_zero.mpr hL0
          exact absurd hcoeff hne
      · omega
  simpa [show 2 * n - n = n by omega] using hdrop n le_rfl

theorem lagrange_degree_drop (n : ℕ) (t z : Fin (2 * n + 1) → ℚ)
    (ht : Function.Injective t)
    (hvan : ∀ d : ℕ, d < n →
      ∑ i : Fin (2 * n + 1), z i * (t i) ^ d / ∏ j ∈ Finset.univ.erase i, (t i - t j) = 0) :
    ∃ R : Polynomial ℚ, R.natDegree ≤ n ∧ ∀ i, R.eval (t i) = z i := by
  have hLeval : ∀ i, (Lagrange.interpolate Finset.univ t z).eval (t i) = z i := fun i =>
    Lagrange.eval_interpolate_at_node z ht.injOn (Finset.mem_univ i)
  have hLdeg0 : (Lagrange.interpolate Finset.univ t z).natDegree ≤ 2 * n := by
    have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := t) z ht.injOn
    by_cases h0 : Lagrange.interpolate Finset.univ t z = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      have hlt' : (Lagrange.interpolate Finset.univ t z).natDegree < 2 * n + 1 := by exact_mod_cast hlt
      omega
  exact ⟨Lagrange.interpolate Finset.univ t z,
    degree_drop_aux n t z ht hvan (Lagrange.interpolate Finset.univ t z) hLdeg0 hLeval, hLeval⟩

end OMA.P_mo_503713_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1.H1 :=
  OMA.P_mo_503713_R1_H2_R1_H1.lagrange_degree_drop
