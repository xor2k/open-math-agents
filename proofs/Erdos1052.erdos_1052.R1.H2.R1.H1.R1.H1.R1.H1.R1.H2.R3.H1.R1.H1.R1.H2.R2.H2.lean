import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
If the exponent of two is congruent to 428 modulo 856, the unitary divisor product
forces two factors of five, contradicting the restriction on repeated odd primes.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private lemma prime_6379 : Nat.Prime 6379 := by norm_num
private lemma prime_12757 : Nat.Prime 12757 := by norm_num
private lemma prime_4209809 : Nat.Prime 4209809 := by norm_num

private lemma dvd_two_pow_428_add_one : 4209809 ∣ 2 ^ 428 + 1 := by
  have h22 : 2 ^ 22 ≡ 4194304 [MOD 4209809] := by norm_num [Nat.ModEq]
  have h32 : 2 ^ 32 ≡ 962116 [MOD 4209809] := by norm_num [Nat.ModEq]
  have h44 : 2 ^ 44 ≡ 445912 [MOD 4209809] := by
    calc 2 ^ 44 = (2 ^ 22) ^ 2 := by ring
      _ ≡ 4194304 ^ 2 [MOD 4209809] := h22.pow 2
      _ ≡ 445912 [MOD 4209809] := by norm_num [Nat.ModEq]
  have h88 : 2 ^ 88 ≡ 4022865 [MOD 4209809] := by
    calc 2 ^ 88 = (2 ^ 44) ^ 2 := by ring
      _ ≡ 445912 ^ 2 [MOD 4209809] := h44.pow 2
      _ ≡ 4022865 [MOD 4209809] := by norm_num [Nat.ModEq]
  have h176 : 2 ^ 176 ≡ 2434627 [MOD 4209809] := by
    calc 2 ^ 176 = (2 ^ 88) ^ 2 := by ring
      _ ≡ 4022865 ^ 2 [MOD 4209809] := h88.pow 2
      _ ≡ 2434627 [MOD 4209809] := by norm_num [Nat.ModEq]
  have h352 : 2 ^ 352 ≡ 1766938 [MOD 4209809] := by
    calc 2 ^ 352 = (2 ^ 176) ^ 2 := by rw [← pow_mul]
      _ ≡ 2434627 ^ 2 [MOD 4209809] := h176.pow 2
      _ ≡ 1766938 [MOD 4209809] := by norm_num [Nat.ModEq]
  have h428 : 2 ^ 428 ≡ 4209808 [MOD 4209809] := by
    calc 2 ^ 428 = 2 ^ 352 * 2 ^ 44 * 2 ^ 32 := by rw [← pow_add, ← pow_add]
      _ ≡ 1766938 * 445912 * 962116 [MOD 4209809] := (h352.mul h44).mul h32
      _ ≡ 4209808 [MOD 4209809] := by norm_num [Nat.ModEq]
  exact Nat.modEq_zero_iff_dvd.mp ((h428.add_right 1).trans (by norm_num [Nat.ModEq]))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n perfect repeated _ _ _ _ _ _ _ _ _ residue
  exfalso
  have hn : n ≠ 0 := perfect.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have prime := Nat.prime_of_mem_primeFactors hp
    have positive := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    have square : p ^ 2 ∣ n := (prime.pow_dvd_iff_le_factorization hn).mpr (by omega)
    exact hp3 ((repeated p).mp ⟨prime, hp2, square⟩)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (by norm_num : 3 ∣ 3 ^ 2).trans ((repeated 3).mpr rfl).2.2, hn⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect h3 (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at primes
  obtain ⟨fromShift, fromPower, uniqueShift, _⟩ :=
    facts primes (prime_dvd_prime_pow Nat.prime_three) balance
  rw [← Nat.factorization_def n Nat.prime_two] at residue
  have powerDivisor := two_pow_add_one_dvd_of_odd_mul residue
  have h4209809 : 4209809 ∈ P := fromPower 4209809 prime_4209809 (by norm_num) (by simp)
    (dvd_two_pow_428_add_one.trans powerDivisor)
  have h12757 : 12757 ∈ P := fromShift 12757 prime_12757 (by norm_num) (by simp)
    4209809 h4209809 (by norm_num)
  have h6379 : 6379 ∈ P := fromShift 6379 prime_6379 (by norm_num) (by simp)
    12757 h12757 (by norm_num)
  exact (by norm_num : 4209809 ≠ 6379)
    (uniqueShift 5 (by norm_num) (by norm_num) (by simp)
      4209809 h4209809 6379 h6379 (by norm_num) (by norm_num))
