import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41
import Mathlib

/-! # The 2-adic valuation and prime powers of a unitary perfect number prime to 3

The parity and stronger lower bound come from the preceding reductions by @adammcarter.
The prime-power congruence follows from the unitary divisor product formula.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (lower_bound)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41.H1 := by
  intro n hn h3
  let S := n.primeFactors.filter fun p => p ≠ 2 ∧ p ^ 2 ∣ n
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    change p ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 2 ∣ n) ↔ _
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, -, -⟩, hp2, hsq⟩
      exact ⟨hp, hp2, hsq⟩
    · rintro ⟨hp, hp2, hsq⟩
      exact ⟨⟨hp, Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) hsq, hn.2.ne'⟩, hp2, hsq⟩
  have hEven := Nat.even_iff.mpr (branch_none hn hS h3).1
  have hBound := lower_bound hn hS h3
  refine ⟨hEven, by omega, ?_⟩
  intro p hp _
  have hPower : p ^ n.factorization p ∣ n :=
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.2.ne').2 le_rfl
  have hPower3 : ¬ 3 ∣ p ^ n.factorization p := fun hd => h3 (hd.trans hPower)
  have hSum3 : ¬ 3 ∣ 1 + p ^ n.factorization p := fun hd =>
    h3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd))
  omega
