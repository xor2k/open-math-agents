import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne
if it occurs to the first power. -/

-- The unitary divisor product formula `prod_eq_two_mul` is from @adammcarter's reduction.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp₂ hmin hfactor
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpodd := hpprime.eq_two_or_odd.resolve_left hp₂
  have htwo : 2 ∣ p + 1 := by omega
  have hpdvd : p + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    simpa [hfactor, Nat.add_comm] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have honly : ∀ q ∈ (p + 1).primeFactors, q = 2 := by
    intro q hq
    by_contra hq₂
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqn : q ∣ n :=
      (hqprime.dvd_mul.mp (hqdvd.trans hpdvd)).resolve_left fun h =>
        hq₂ ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h)
    have hpq := hmin q (Nat.mem_primeFactors.mpr ⟨hqprime, hqn, hn.2.ne'⟩) hq₂
    have hbound := Nat.le_of_dvd (Nat.succ_pos p)
      (Nat.prime_two.dvd_mul_of_dvd_ne (fun h => hq₂ h.symm) hqprime htwo hqdvd)
    have hpge := hpprime.two_le
    omega
  have hpos : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have hsupport : (p + 1).primeFactors = {2} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hpos⟩, honly⟩
  refine ⟨(p + 1).factorization 2, ?_⟩
  calc
    p + 1 = ∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q :=
      Nat.prod_primeFactors_pow_factorization hpos
    _ = 2 ^ (p + 1).factorization 2 := by rw [hsupport, Finset.prod_singleton]
