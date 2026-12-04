import OMAStatements.S_mo_360388
import Mathlib

open OMA.S_mo_360388
open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_360388.main := by
  intro p hp hp_gt
  obtain ⟨k, hk⟩ := hp.even_sub_one (by omega)
  have hindex : p - 1 = 2 * k := by omega
  let primes : Finset ℕ :=
    (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ q - 1 ∣ 2 * k)
  have hp_mem : p ∈ primes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hindex.dvd⟩
  let remainder : ℚ := ∑ q ∈ primes.erase p, (1 : ℚ) / q
  obtain ⟨a, ha⟩ := Bernoulli.vonStaudt_clausen k
  change (a : ℚ) = bernoulli (2 * k) + ∑ q ∈ primes, (1 : ℚ) / q at ha
  rw [← Finset.add_sum_erase primes (fun q : ℕ => (1 : ℚ) / q) hp_mem] at ha
  change (a : ℚ) = bernoulli (2 * k) + ((1 : ℚ) / p + remainder) at ha
  have hsplit : (1 : ℚ) / p = (a : ℚ) - (bernoulli (2 * k) + remainder) := by
    rw [ha]
    ring
  have hsum_den : (bernoulli (2 * k) + remainder).den = p := by
    rw [← Rat.intCast_sub_den a (bernoulli (2 * k) + remainder), ← hsplit]
    simp [hp.ne_zero]
  have hcoprime :
      (∏ q ∈ primes.erase p, ((1 : ℚ) / q).den).Coprime p := by
    refine Nat.Coprime.prod_left fun q hq => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have hq_prime : q.Prime := (Finset.mem_filter.mp hmem).2.1
    rw [show ((1 : ℚ) / q).den = q by simp [hq_prime.ne_zero]]
    exact (Nat.coprime_primes hq_prime hp).mpr hne
  have hremainder : ¬ p ∣ remainder.den := by
    apply hp.coprime_iff_not_dvd.mp
    exact (Nat.Coprime.of_dvd_left
      (Rat.den_sum_dvd_prod_den (primes.erase p) (fun q : ℕ => (1 : ℚ) / q))
      hcoprime).symm
  have hden : p ∣ (bernoulli (p - 1)).den := by
    rw [hindex]
    have hprod := Rat.add_den_dvd (bernoulli (2 * k)) remainder
    rw [hsum_den] at hprod
    exact (hp.dvd_mul.mp hprod).resolve_right hremainder
  constructor
  · simp only [coeff, if_pos rfl, Int.natCast_dvd]
    exact fun hnum =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt hnum hden (bernoulli (p - 1)).reduced
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    have hden_int : (p : ℤ) ∣ ((bernoulli (p - 1)).den : ℤ) :=
      Int.natCast_dvd_natCast.mpr hden
    rw [coeff, if_neg hn0, Int.dvd_neg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hden_int _) _
