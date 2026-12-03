import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H4_R1
import Mathlib

/-!
Under `H2`'s hypotheses, `229 + 1` and `137 + 1` give two factors of 23
in the unitary-divisor sum. This is the obstruction of @tugayabdulla.
The balance lemmas are due to @adammcarter, with the normalization adapted
from @TLCSglobal's proof of `R3.H1.R2.H3`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R2_H4_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hPerfect hSquare hThree _ _ _ _ hOdd hDiv
  exfalso
  have hn0 : n ≠ 0 := hPerfect.2.ne'
  have hSimple (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      n.factorization p = 1 := by
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hPos := hPrime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hSmall : ¬ 2 ≤ n.factorization p := by
      intro hExp
      exact hp3 ((hSquare p).mp ⟨hPrime, hp2, (hPrime.pow_dvd_iff_le_factorization hn0).mpr hExp⟩)
    omega
  have hThreeMem : 3 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos ?_, hn0⟩
    rw [hThree]
    decide
  obtain ⟨hPrimes, hBalance⟩ := kernel_balance_one hPerfect hThreeMem (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two, hThree] at hBalance
  obtain ⟨hFromSuccessor, hFromTwo, hUniqueSource, _, _, _, hFromThree, _⟩ :=
    facts hPrimes (prime_dvd_prime_pow (e := 7) Nat.prime_three) hBalance
  have hOddMultiple : padicValNat 2 n % (2 * 541) = 541 := by
    obtain ⟨k, hk⟩ := hDiv
    omega
  have hPowDiv : 2 ^ 541 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) hOddMultiple)
  have h86561Div : 86561 ∣ 2 ^ padicValNat 2 n + 1 :=
    (show 86561 ∣ 2 ^ 541 + 1 by decide +kernel).trans hPowDiv
  have h86561 := hFromTwo 86561 (by norm_num) (by decide) (by decide) h86561Div
  have h229 := hFromSuccessor 229 (by norm_num) (by decide) (by decide) 86561 h86561 (by norm_num)
  have h547 := hFromThree 547 (by norm_num) (by decide) (by decide) (by norm_num)
  have h137 := hFromSuccessor 137 (by norm_num) (by decide) (by decide) 547 h547 (by norm_num)
  have hEq := hUniqueSource 23 (by norm_num) (by decide) (by decide)
    229 h229 137 h137 (by norm_num) (by norm_num)
  exact (by decide : (229 : ℕ) ≠ 137) hEq
