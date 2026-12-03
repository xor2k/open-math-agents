import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1
import Mathlib

/-!
Product admissibility excludes a common prime divisor of a form's coefficients,
as in @dogaozden's proof of the single-form reduction.
-/

theorem OMA.solution : OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H1 := by
  intro hUnbounded k hk a b hAdmissible hNotConstant
  have hPointwise : ∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i) := by
    intro p hp
    obtain ⟨n, hn⟩ := hAdmissible p hp
    refine ⟨n, ?_⟩
    intro i hi
    have hFactor : (a i : ℕ) * n + b i ∣ ∏ j, ((a j : ℕ) * n + b j) :=
      Finset.dvd_prod_of_mem (fun j => (a j : ℕ) * n + b j) (Finset.mem_univ i)
    exact hn (hi.trans hFactor)
  have hCoprime : ∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i) := by
    intro i
    apply Nat.coprime_of_dvd
    intro p hp hpa hpb
    obtain ⟨n, hn⟩ := hPointwise p hp
    exact hn i (dvd_add (dvd_mul_of_dvd_left hpa n) hpb)
  have hDistinct : ∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j := by
    simpa only [Classical.not_forall, not_and_or] using hNotConstant
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨n, hn, hPrime⟩ := hUnbounded hk a b hCoprime hPointwise hDistinct N
  exact ⟨n, hPrime, hn⟩
