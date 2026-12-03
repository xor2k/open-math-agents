import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2
import Mathlib

/-!
The unitary divisor sum factors over prime powers. The largest odd prime
occurring to exponent one divides the product of the divisor sums for the power
of two and the repeated odd prime powers, as in `Erdos1052.erdos_1052.R2`.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

-- The evenness argument follows the companion proof
-- `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R2.H2.lean`.
private theorem two_mem_primeFactors_of_unitary_balance {n : ℕ} (hn : n ≠ 0)
    (hbalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ∈ n.primeFactors := by
  by_contra htwo
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with hcard | hcard | hcard
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.prod_empty] at hbalance
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hmem : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hfactor := prod_primeFactors_pow_self hn
    rw [hp, Finset.prod_singleton] at hbalance hfactor
    have hone : n = 1 := by omega
    exact (Nat.prime_of_mem_primeFactors hmem).not_dvd_one
      (hone ▸ Nat.dvd_of_mem_primeFactors hmem)
  · have hdvd (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ∣ 1 + p ^ n.factorization p := by
      have hpne : p ≠ 2 := fun heq => htwo (heq ▸ hp)
      have hodd : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hpne).pow
      exact even_iff_two_dvd.mp hodd.one_add
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
    rw [Finset.prod_pair hpq, hbalance] at hprod
    have hfour : 4 ∣ 2 * n := (mul_dvd_mul (hdvd p hp) (hdvd q hq)).trans hprod
    exact htwo (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn⟩)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R2.H3 := by
  intro n hn
  let repeated := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let simple := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let corePart := 2 ^ n.factorization 2 * ∏ q ∈ repeated, q ^ n.factorization q
  let coreSum := (1 + 2 ^ n.factorization 2) * ∏ q ∈ repeated, (1 + q ^ n.factorization q)
  obtain ⟨hpos, hbalance⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hbalance
  have htwo := two_mem_primeFactors_of_unitary_balance hpos.ne' hbalance
  have hsplit (f : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors, f (p ^ n.factorization p)) =
        (f (2 ^ n.factorization 2) * ∏ q ∈ repeated, f (q ^ n.factorization q)) *
          ∏ p ∈ simple, f p := by
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => f (p ^ n.factorization p)) htwo,
      ← Finset.prod_filter_not_mul_prod_filter (n.primeFactors.erase 2)
        (fun p => n.factorization p = 1) (fun p => f (p ^ n.factorization p)),
      ← Finset.filter_ne' n.primeFactors 2, Finset.filter_filter, Finset.filter_filter, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hn_split : n = corePart * ∏ p ∈ simple, p :=
    (prod_primeFactors_pow_self hpos.ne').symm.trans (hsplit id)
  have hcore_balance : coreSum * (∏ p ∈ simple, (1 + p)) =
      (2 * corePart) * ∏ p ∈ simple, p := by
    calc
      coreSum * (∏ p ∈ simple, (1 + p)) = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        (hsplit (fun m => 1 + m)).symm
      _ = 2 * n := hbalance
      _ = (2 * corePart) * ∏ p ∈ simple, p := by rw [hn_split, mul_assoc 2 corePart]
  refine ⟨?_, hcore_balance, ?_⟩
  · change Odd (∏ q ∈ repeated, q ^ n.factorization q)
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
    intro q hq
    obtain ⟨hqmem, hqne, _⟩ := Finset.mem_filter.mp hq
    exact ((Nat.prime_of_mem_primeFactors hqmem).odd_of_ne_two hqne).pow
  · have hcore_pos : 0 < coreSum := by
      unfold coreSum
      exact mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
    refine support_bound hcore_pos ?_ hcore_balance
    intro p hp
    obtain ⟨hpmem, hpne, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpmem, hpne⟩
