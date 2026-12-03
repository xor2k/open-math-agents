import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4
import Mathlib

/-!
# Proof of `OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2`

Mod-10 prime-power classification and exponent congruence restrictions when `5 ∤ n`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _hn_up h5 hno4 p hp
  rw [Finset.mem_erase] at hp
  rcases hp with ⟨hp2, hp_mem⟩
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp5 : p ≠ 5 := by
    rintro rfl
    exact h5 hpdvd
  have hnot4 : p ^ n.factorization p % 5 ≠ 4 := hno4 p hp_mem hp2
  have hp_odd : p % 2 = 1 := by
    rcases hprime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · exact hodd
  have hpow_odd : p ^ n.factorization p % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd, one_pow]
    rfl
  have hpow_ne0 : p ^ n.factorization p % 5 ≠ 0 := by
    intro h0
    have hdvd5 : 5 ∣ p ^ n.factorization p := Nat.dvd_of_mod_eq_zero h0
    have hdvd_p : 5 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd5
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hprime).mp hdvd_p).symm
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro h23 hmod4
    have he : n.factorization p = 4 * (n.factorization p / 4) + 2 := by omega
    have hpow4 : p ^ n.factorization p % 5 = 4 := by
      rcases h23 with hmod5 | hmod5 <;>
      · rw [Nat.pow_mod, hmod5, he, pow_add, pow_mul]
        norm_num [Nat.mul_mod, Nat.pow_mod]
    exact hnot4 hpow4
  · intro h4
    by_contra hnot_even
    rw [Nat.even_iff] at hnot_even
    have he : n.factorization p = 2 * (n.factorization p / 2) + 1 := by omega
    have hpow4 : p ^ n.factorization p % 5 = 4 := by
      rw [Nat.pow_mod, h4, he, pow_add, pow_mul]
      norm_num [Nat.mul_mod, Nat.pow_mod]
    exact hnot4 hpow4
