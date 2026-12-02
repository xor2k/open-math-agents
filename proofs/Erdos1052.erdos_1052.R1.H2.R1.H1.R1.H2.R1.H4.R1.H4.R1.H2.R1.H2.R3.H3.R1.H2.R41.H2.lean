import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1_H2_R41
import Mathlib

/-!
# The smallest odd prime factor of a unitary perfect number

If the smallest odd prime factor `p` occurs to exponent one, then `p + 1` is a power of two.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1 (single_dvd)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hfactor
  have hp_dvd : p + 1 ∣ 2 * n := by
    simpa [hfactor, Nat.add_comm] using single_dvd hn hp
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro q hq hqd
  by_contra hq₂
  have hq_not_dvd_two : ¬ q ∣ 2 := fun hd =>
    hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hqn : q ∣ n := (hq.dvd_mul.mp (hqd.trans hp_dvd)).resolve_left hq_not_dvd_two
  have hp_le_q : p ≤ q := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) hq₂
  have hqp : q = p := by
    have hq_le := Nat.le_of_dvd (Nat.succ_pos p) hqd
    have hp_odd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp₂)
    have hq_odd := Nat.odd_iff.mp (hq.odd_of_ne_two hq₂)
    omega
  subst q
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hqd)
