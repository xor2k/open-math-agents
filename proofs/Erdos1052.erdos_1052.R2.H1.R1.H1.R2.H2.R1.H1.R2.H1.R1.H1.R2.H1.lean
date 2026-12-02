import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2
import Mathlib

/-! The contribution of the prime 2 to the unitary-divisor sum divides the odd part. -/

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

-- Parity argument from Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R2.H2.
private lemma two_mem_of_product_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  by_contra htwo
  have hn0 := hn.2.ne'
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hnonempty : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have heven (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ∣ 1 + p ^ n.factorization p := by
    have hp2 : p ≠ 2 := fun h => htwo (h ▸ hp)
    have hpodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
    exact (odd_one.add_odd hpodd).two_dvd
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra! h
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have hpair := Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
      (fun r => 1 + r ^ n.factorization r) hsub
    rw [Finset.prod_pair hpq, hprod] at hpair
    have hfour : 4 ∣ 2 * n := (mul_dvd_mul (heven p hp) (heven q hq)).trans hpair
    exact htwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn0⟩)
  have hcard1 : n.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr hnonempty
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
  have hself := prod_primeFactors_pow_self hn0
  rw [hp, Finset.prod_singleton] at hprod hself
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hprod := (sum_udiv_eq_prod hpos.ne').symm.trans hsum
  have htwo := two_mem_of_product_balance hn hprod
  have ha := Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors htwo)
  let a := n.factorization 2
  change 1 + 2 ^ a ∣ n / 2 ^ a ∧
    ∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ a → r ∈ n.primeFactors.erase 2
  have hodd : Odd (1 + 2 ^ a) := by
    have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    exact odd_one.add_even (even_iff_two_dvd.mpr hd)
  have hseed : 1 + 2 ^ a ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) htwo
  have hseed_n := hodd.coprime_two_right.dvd_of_dvd_mul_left hseed
  have hpow : 2 ^ a ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
  have hseed_quot : 1 + 2 ^ a ∣ n / 2 ^ a := by
    apply (Nat.dvd_div_iff_mul_dvd hpow).mpr
    exact (hodd.coprime_two_right.pow_right a).symm.mul_dvd_of_dvd_of_dvd hpow hseed_n
  refine ⟨hseed_quot, fun r hr hd => Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
  · rintro rfl
    exact hodd.not_two_dvd_nat hd
  · exact Nat.mem_primeFactors.mpr ⟨hr, hd.trans hseed_n, hpos.ne'⟩
