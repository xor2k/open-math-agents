import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# A cardinality bound for large prime divisors of fixed order

The product of the distinct primes in the order class divides `2 ^ d - 1`.
Comparing its `k`th power with the product of the individual lower bounds gives the result.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k d hk hd S hS
  have hbase : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hdiv : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
    intro p hp
    have hpow : (2 : ZMod p) ^ d = 1 := (hS p hp).2.1 ▸ pow_orderOf_eq_one (2 : ZMod p)
    exact ((ZMod.natCast_eq_natCast_iff 1 (2 ^ d) p).mp (by simpa using hpow.symm)).dvd'
  have hprod : (∏ p ∈ S, p) ∣ 2 ^ d - 1 := by
    refine Finset.prod_dvd_of_isRelPrime (s := id) ?_ hdiv
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hpq)
  have hprod_lt : (∏ p ∈ S, p) < 2 ^ d :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hbase) hprod).trans_lt
      (Nat.sub_lt (zero_lt_one.trans hbase) Nat.one_pos)
  have hbound : ((2 : ℕ) ^ d) ^ S.card ≤ (∏ p ∈ S, p) ^ k := by
    rw [← Finset.prod_pow, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (hS p hp).2.2.le
  exact ((pow_lt_pow_iff_right₀ hbase).mp
    (hbound.trans_lt (Nat.pow_lt_pow_left hprod_lt hk.ne'))).le
