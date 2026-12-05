import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H3 := by
  intro n hn hbalance
  let s := n.primeFactors.erase 2
  let f (p : ℕ) : ℕ := 1 + p ^ n.factorization p
  have hprod : (s.prod fun _ => (2 : ℕ)) ∣ s.prod f := by
    refine Finset.prod_dvd_prod_of_dvd (fun _ => (2 : ℕ)) f ?_
    intro p hp
    obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
    have hp_odd : Odd p := (Nat.prime_of_mem_primeFactors hp_mem).odd_of_ne_two hp_ne
    have hp_pow : Odd (p ^ n.factorization p) := hp_odd.pow
    exact hp_pow.one_add.two_dvd
  have hpow : (2 : ℕ) ^ s.card ∣ s.prod f := by
    simpa only [Finset.prod_const] using hprod
  have hdiv : (2 : ℕ) ^ s.card ∣ 2 * n := by
    rw [← hbalance]
    exact dvd_trans hpow
      (Finset.prod_dvd_prod_of_subset s n.primeFactors f
        (Finset.erase_subset 2 n.primeFactors))
  have hn0 : n ≠ 0 := ne_of_gt hn
  have htwo : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1
  have hbound := (Nat.prime_two.pow_dvd_iff_le_factorization
    (mul_ne_zero htwo hn0)).mp hdiv
  rw [Nat.factorization_mul htwo hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.add_comm 1] at hbound
  exact hbound
