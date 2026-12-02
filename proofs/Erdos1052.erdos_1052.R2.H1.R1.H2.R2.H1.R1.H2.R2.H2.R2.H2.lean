import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2
import Mathlib

/-! Prime exponent identities and bounds from the unitary divisor product. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H2 := by
  intro n hn hprod
  have hnonzero (p : ℕ) : 1 + p ^ n.factorization p ≠ 0 := by positivity
  have hsum (q : ℕ) :
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q =
        (2 : ℕ).factorization q + n.factorization q := by
    rw [← Nat.factorization_prod_apply (fun p _ => hnonzero p), hprod,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.ne', Finsupp.add_apply]
  constructor
  · have hfull :
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
          n.factorization 2 + 1 := by
      simpa [Nat.prime_two.factorization_self, Nat.add_comm] using hsum 2
    by_cases hmem : 2 ∈ n.primeFactors
    · have he : n.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp hmem
      have hd : 2 ∣ (2 : ℕ) ^ n.factorization 2 := dvd_pow_self 2 he
      have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        have hone : (2 : ℕ) ∣ 1 := (Nat.dvd_add_iff_left hd).mpr h
        norm_num at hone
      rw [← hfull]
      exact Finset.sum_erase _ hzero
    · simpa [Finset.erase_eq_of_notMem hmem] using hfull
  · intro ℓ hℓ hℓ₂
    have htotal :
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization ℓ =
          n.factorization ℓ := by
      simpa [Nat.prime_two.factorization, Finsupp.single_apply, hℓ₂.symm] using hsum ℓ
    let s := n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)
    change s.card ≤ n.factorization ℓ
    calc
      s.card = ∑ p ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ s, (1 + p ^ n.factorization p).factorization ℓ := by
        apply Finset.sum_le_sum
        intro p hp
        have hmod := (Finset.mem_filter.mp hp).2
        have hd : ℓ ∣ 1 + p ^ n.factorization p := by
          apply Nat.dvd_of_mod_eq_zero
          rw [← Nat.add_mod_mod, hmod, Nat.add_comm 1, Nat.sub_add_cancel hℓ.one_lt.le,
            Nat.mod_self]
        exact hℓ.factorization_pos_of_dvd (hnonzero p) hd
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization ℓ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n.factorization ℓ := htotal
