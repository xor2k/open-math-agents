import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib

/-! For an even unitary perfect number, the unitary-divisor product identity
gives a rational product formula, a divisibility for each odd prime-power
factor, and a count weighted by the powers of two dividing the odd-prime terms. -/

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

private lemma count_le_factorization {p e : ℕ} (hp : Odd p) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) +
      (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤ (1 + p ^ e).factorization 2 := by
  have hne : 1 + p ^ e ≠ 0 := by positivity
  by_cases h8 : e = 1 ∧ p % 8 = 7
  · have h4 : e = 1 ∧ p % 4 = 3 := ⟨h8.1, by have := h8.2; omega⟩
    have hd : 2 ^ 3 ∣ 1 + p ^ e := by
      rw [h8.1, pow_one]
      have := h8.2
      norm_num
      omega
    simpa only [if_pos h4, if_pos h8] using
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hd
  · by_cases h4 : e = 1 ∧ p % 4 = 3
    · have hd : 2 ^ 2 ∣ 1 + p ^ e := by
        rw [h4.1, pow_one]
        have := h4.2
        norm_num
        omega
      simpa only [if_pos h4, if_neg h8] using
        (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hd
    · have hd : 2 ∣ 1 + p ^ e := by
        rw [add_comm, ← even_iff_two_dvd]
        exact (hp.pow).add_one
      simpa only [if_neg h4, if_neg h8] using
        (Nat.prime_two.dvd_iff_one_le_factorization hne).mp hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1.H3 := by
  intro n hn _ _ _ _ ha _ _ _ _
  set a := padicValNat 2 n
  set s := n.primeFactors.erase 2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ha_pos : 0 < a := ha.pos
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by rw [hfac]; exact ha_pos)
  have hsplit : (1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ n.factorization p)) = 2 * n := by
    rw [← hfac]
    exact (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).trans
      (prod_eq_two_mul hn)
  have prime_of_mem : ∀ p ∈ s, p.Prime :=
    fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  refine ⟨?_, ?_, ?_⟩
  · have hself : 2 ^ a * (∏ p ∈ s, p ^ n.factorization p) = n := by
      rw [← hfac]
      exact (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).trans
        (prod_primeFactors_pow_self hn0)
    have hnumQ : (1 + (2 : ℚ) ^ a) * (∏ p ∈ s, (1 + (p : ℚ) ^ n.factorization p)) =
        2 * (n : ℚ) := by exact_mod_cast hsplit
    have hdenQ : (2 : ℚ) ^ a * (∏ p ∈ s, (p : ℚ) ^ n.factorization p) = n := by
      exact_mod_cast hself
    have hpowQ : ∀ p ∈ s, (p : ℚ) ^ n.factorization p ≠ 0 := by
      intro p hp
      have hp0 := (prime_of_mem p hp).pos
      positivity
    have hterm : ∀ p ∈ s, 1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      intro p hp
      rw [add_div, div_self (hpowQ p hp), add_comm]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    apply (div_eq_div_iff (Finset.prod_ne_zero_iff.mpr hpowQ) (by positivity)).mpr
    rw [add_comm ((2 : ℚ) ^ a) 1, mul_comm _ (1 + (2 : ℚ) ^ a), hnumQ, mul_assoc, hdenQ]
  · intro q hq
    have hcop : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by
      exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
    apply hcop.dvd_of_dvd_mul_left
    rw [mul_left_comm, Finset.mul_prod_erase s (fun r => 1 + r ^ n.factorization r) hq, hsplit]
    exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
  · -- The valuation balance follows by splitting off 2 as in
    -- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R1.H1.R1.H2.
    have hzero : (1 + 2 ^ a).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self 2 ha_pos.ne')).mp hd)
    have hprod_ne : (∏ p ∈ s, (1 + p ^ n.factorization p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    have hsum : ∑ p ∈ s, (1 + p ^ n.factorization p).factorization 2 = a + 1 := by
      have hv := congrArg (fun m : ℕ => m.factorization 2) hsplit
      change ((1 + 2 ^ a) * (∏ p ∈ s, (1 + p ^ n.factorization p))).factorization 2 =
        (2 * n).factorization 2 at hv
      rw [Nat.factorization_mul (by positivity) hprod_ne, Finsupp.add_apply, hzero, zero_add,
        Nat.factorization_prod_apply (fun _ _ => by positivity),
        Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
        Nat.prime_two.factorization_self, hfac, add_comm 1 a] at hv
      exact hv
    rw [← hsum, Finset.card_eq_sum_ones s, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    exact count_le_factorization ((prime_of_mem p hp).odd_of_ne_two (Finset.ne_of_mem_erase hp))
