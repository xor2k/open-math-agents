import OMAReductions.R_oeis_a377142_R1_H1_R1
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Totient

-- Credit: @The-Little-Bee
open OMA.S_oeis_a377142

/-- Two distinct odd prime divisors would contribute two even totients. -/
private theorem prime_power_of_totient {n : ℕ} (hn : 2 ≤ n) (hodd : ¬ 2 ∣ n)
    (hfour : ¬ 4 ∣ n.totient) : IsPrimePow n := by
  by_contra h
  obtain ⟨p, hp, q, hq, hpq⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp h
  have pp := Nat.prime_of_mem_primeFactors hp
  have pq := Nat.prime_of_mem_primeFactors hq
  have pd := Nat.dvd_of_mem_primeFactors hp
  have qd := Nat.dvd_of_mem_primeFactors hq
  have gt_two (s : ℕ) (hs : s.Prime) (hd : s ∣ n) : 2 < s := by
    have hs2 : s ≠ 2 := fun h => hodd (h ▸ hd)
    exact lt_of_le_of_ne hs.two_le hs2.symm
  have cop := (Nat.coprime_primes pp pq).mpr hpq
  have muldiv := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd pd qd)
  rw [Nat.totient_mul cop] at muldiv
  exact hfour ((mul_dvd_mul (Nat.totient_even (gt_two p pp pd)).two_dvd
    (Nat.totient_even (gt_two q pq qd)).two_dvd).trans muldiv)

theorem OMA.solution : OMA.R_oeis_a377142_R1_H1_R1.H1 := by
  intro m hm
  obtain ⟨hmpos, heq⟩ := hm
  have hgt : 1 < m := by
    by_contra! h
    have : m = 1 := by omega
    subst m
    norm_num at heq
  let n := 2 * m - 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hodd : ¬ 2 ∣ n := by dsimp [n]; omega
  have hfour : ¬ 4 ∣ n.totient := by
    obtain ⟨a, ha⟩ := Nat.totient_even (by omega : 2 < 2 * m)
    intro ⟨b, hb⟩
    change (2 * m - 1).totient = 4 * b at hb
    omega
  obtain ⟨r, e, hr, he, hpow⟩ :=
    (isPrimePow_nat_iff n).mp (prime_power_of_totient hn hodd hfour)
  have rd : r ∣ n := hpow ▸ dvd_pow_self r he.ne'
  have rOdd : ¬ 2 ∣ r := fun h => hodd (h.trans rd)
  have factor : r - 1 ∣ n.totient := by
    simpa only [Nat.totient_prime hr] using Nat.totient_dvd_of_dvd rd
  have rFour : ¬ 4 ∣ r - 1 := fun h => hfour (h.trans factor)
  exact ⟨r, e, hr, by omega, he, hpow.symm⟩
