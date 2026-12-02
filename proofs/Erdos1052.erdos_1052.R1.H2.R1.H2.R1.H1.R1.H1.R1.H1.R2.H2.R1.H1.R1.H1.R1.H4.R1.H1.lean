import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-! A prime dividing a unitary perfect number divides a factor of its unitary
divisor sum. For 31, 223 and 607, the small bases are excluded by odd powers
of 2 modulo these primes and by the exponents of the small odd prime factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

private theorem not_dvd_two_pow_add_one {s d : ℕ} (a : ℕ) (hd : Odd d)
    (hpow : (2 : ZMod s) ^ d = 1) (hne : (-1 : ZMod s) ≠ 1) :
    ¬ s ∣ 1 + 2 ^ a := by
  intro h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have ha : (2 : ZMod s) ^ a = -1 := by
    calc
      (2 : ZMod s) ^ a = (1 + (2 : ZMod s) ^ a) - 1 := by ring
      _ = -1 := by rw [hz, zero_sub]
  apply hne
  calc
    (-1 : ZMod s) = (-1 : ZMod s) ^ d := by rw [hd.neg_pow, one_pow]
    _ = ((2 : ZMod s) ^ a) ^ d := by rw [ha]
    _ = ((2 : ZMod s) ^ d) ^ a := by rw [← pow_mul, Nat.mul_comm a d, pow_mul]
    _ = 1 := by rw [hpow, one_pow]

set_option maxRecDepth 4096 in
private theorem seed_excluded (s a : ℕ) (hs : s ∈ ({31, 223, 607} : Finset ℕ)) :
    ¬ s ∣ 1 + 2 ^ a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact not_dvd_two_pow_add_one (d := 5) a (by decide) (by decide) (by decide)
  · exact not_dvd_two_pow_add_one (d := 37) a (by decide) (by decide) (by decide)
  · exact not_dvd_two_pow_add_one (d := 303) a (by decide) (by decide) (by decide)

private theorem small_prime_successor_excluded {s b : ℕ}
    (hs : s ∈ ({31, 223, 607} : Finset ℕ))
    (hb : b ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) :
    ¬ s ∣ 1 + b := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hb
  rcases hs with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1 in
/-- Each of 31, 223 and 607 that divides the number has a source with base at least 2100. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro n hn S hS hlarge hsmall s hs hsn
  have hPrime : s.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdiv : s ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hsn 2
  obtain ⟨b, hb, hsb⟩ := (Prime.dvd_finsetProd_iff hPrime.prime _).mp hdiv
  refine ⟨b, hb, ?_, hsb⟩
  by_contra! hblt
  obtain ⟨hbPrime, hbn, hn0⟩ := Nat.mem_primeFactors.mp hb
  by_cases hb2 : b = 2
  · subst b
    exact seed_excluded s (n.factorization 2) hs hsb
  have hnotSq : ¬ b ^ 2 ∣ n := fun hsq =>
    (not_lt_of_ge (hlarge b ((hS b).mpr ⟨hbPrime, hb2, hsq⟩))) hblt
  have hfac1 : 1 ≤ n.factorization b :=
    (hbPrime.pow_dvd_iff_le_factorization hn0).mp (by simpa only [pow_one] using hbn)
  have hfac2 : ¬ 2 ≤ n.factorization b := fun h =>
    hnotSq ((hbPrime.pow_dvd_iff_le_factorization hn0).mpr h)
  have hfac : n.factorization b = 1 := by omega
  rw [hfac, pow_one] at hsb
  exact small_prime_successor_excluded hs (hsmall b hbPrime hbn hblt) hsb
