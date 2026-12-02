import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# The odd prime-power product and the exponent-one prime bound

Split the unitary-divisor product at the prime 2 and according to the
exponents of the odd primes. The largest exponent-one prime divides
the product of the shifted prime powers outside that set.
-/

open Nat Finset
open scoped BigOperators

-- Parity argument from Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.
private lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  by_contra h2
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hgt
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hpm)
    have hge3 : 3 ≤ p := by have := hprime.two_le; omega
    have hfpos : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have hpow3 : 3 ≤ p ^ n.factorization p :=
      calc 3 ≤ p := hge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos hfpos
    rw [hp, Finset.prod_singleton] at hbal hself
    omega
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    have hq2 : q ≠ 2 := fun heq => h2 (heq ▸ hq)
    have hd_p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hd_q : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4 : 4 ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub
      rw [Finset.prod_pair hpq] at hpr
      exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hd_p hd_q).trans hpr
    have h2n : 2 ∣ n := by omega
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hpos, hsum⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have htwo := two_mem_primeFactors hn hsum
  have hdisjoint : Disjoint R S :=
    Finset.disjoint_filter.mpr fun _ _ hR hS => hR.2 hS.2
  have hunion : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit (f : ℕ → ℕ) :
      ∏ p ∈ n.primeFactors, f p = (f 2 * ∏ q ∈ R, f q) * ∏ p ∈ S, f p := by
    rw [← Finset.mul_prod_erase n.primeFactors f htwo, hunion,
      Finset.prod_union hdisjoint, mul_assoc]
  have hS (p : ℕ) (hp : p ∈ S) : n.factorization p = 1 :=
    (Finset.mem_filter.mp hp).2.2
  have hpow : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
    Finset.prod_congr rfl fun p hp => by rw [hS p hp, pow_one]
  have hshift : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [hS p hp, pow_one]
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  rw [hsplit, hpow] at hself
  rw [hsplit, hshift] at hsum
  conv at hsum =>
    rhs
    rw [← hself, ← mul_assoc]
  refine ⟨?_, hsum, ?_⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    obtain ⟨q, hq, hdq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hqm, hq2, _⟩ := Finset.mem_filter.mp hq
    have hodd := ((Nat.prime_of_mem_primeFactors hqm).odd_of_ne_two hq2).pow
      (n := n.factorization q)
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdq)
  · apply OMA.R_Erdos1052_erdos_1052_R2.support_bound _ _ hsum
    · exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    · intro p hp
      obtain ⟨hpm, hp2, _⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpm, hp2⟩
