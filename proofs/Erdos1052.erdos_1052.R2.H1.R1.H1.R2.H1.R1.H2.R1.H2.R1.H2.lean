import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! The 2-adic valuation of the unitary divisor sum bounds the two prime counts in `H2`. -/

open OMA.R_Erdos1052_erdos_1052_R2

-- The unitary divisor product formula is from Erdos1052.erdos_1052.R2.
-- The valuation count follows Erdos1052.erdos_1052.R5.H2.R1.H1.
private theorem odd_prime_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    (n.primeFactors.erase 2).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        n.factorization 2 + 1 := by
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha.ne'
  have hval := congrArg (fun m : ℕ => m.factorization 2) hprod
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
    (2 * n).factorization 2 at hval
  rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
    Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hval
  have htwo : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have := dvd_pow_self 2 ha.ne'
    omega
  rw [← Finset.add_sum_erase n.primeFactors
    (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem,
    htwo, zero_add] at hval
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
      1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    have hne : 1 + p ^ n.factorization p ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    split_ifs with hc
    · have h := hc.2.nat_add_dvd_pow_add_pow p 1
      rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
      have hfour : 4 ∣ p + 1 := by omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (hfour.trans h)
    · obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).odd_of_ne_two
          (Finset.mem_erase.mp hp).1).pow
      exact (Nat.prime_two.dvd_iff_one_le_factorization hne).mp ⟨k + 1, by omega⟩
  have hcount := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter, hval] at hcount
  have hfilter :
      (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) =
        n.primeFactors.filter (fun p => p ≠ 2 ∧ p % 4 = 3 ∧ Odd (n.factorization p)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilter, add_comm 1] at hcount
  exact hcount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, fun n hn hlt ha => ?_⟩
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  exact False.elim ((not_lt_of_ge (odd_prime_count_le hn ha)) hlt)
