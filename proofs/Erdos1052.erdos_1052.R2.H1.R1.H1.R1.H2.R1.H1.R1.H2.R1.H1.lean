import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! An odd exponent of `2` forces a factor of `3` in a unitary perfect number. -/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn ⟨hodd, hnot3⟩
  exfalso
  obtain ⟨k, hk⟩ := hodd
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hterm : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hk, pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
    decide
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    (sum_udiv_eq_prod hpos.ne').symm.trans hsum
  have hdvd : 3 ∣ 2 * n := by
    rw [← hprod]
    exact hterm.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) htwo)
  exact hnot3 (((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hdvd).resolve_left (by decide))
