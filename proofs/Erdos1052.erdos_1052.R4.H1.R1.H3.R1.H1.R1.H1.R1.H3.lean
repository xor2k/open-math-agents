import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  classical
  simp only [H3]
  intro n x h
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  have hps := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpx : p ∣ 1 + x ^ 2 := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hps
  have hqf := Finset.mem_filter.mp hq
  have heq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hqf.1)).mp hpq
  have hp2 : p ≠ 2 := by
    rw [heq]
    exact hqf.2.1
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (1 : ZMod p) + (x : ZMod p) ^ 2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (1 + x ^ 2) p).2 hpx
  have hsq : (x : ZMod p) ^ 2 = -1 := by
    linear_combination hz
  have hne : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hrem : (p % 4) % 2 = 1 :=
    (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 4)).trans hodd
  exact ⟨p, hp, by omega, hps, hpx⟩
