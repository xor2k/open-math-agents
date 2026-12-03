import OMAStatements.S_mo_301315
import Mathlib

open OMA.S_mo_301315

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  constructor
  · have hp : Nat.Prime 3 := by norm_num
    have hpow : (3 : ℕ) ^ 2 = 9 := by decide
    have hdiv : (9 : ℕ).divisors = {9, 3, 1} := by
      simpa only [hpow] using hp.divisors_sq
    have hfac : (9 : ℕ).primeFactors = {3} := by
      simpa only [hpow] using
        (Nat.primeFactors_prime_pow (k := 2) (by decide) hp)
    rw [psi, hdiv, hfac, Finset.card_singleton,
      Finset.sum_insert (by decide : (9 : ℕ) ∉ ({3, 1} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton] <;> norm_num
  · decide
