import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Every least odd prime factor above `c` belongs to `S`, and the multiplicity
of `3` in the product of the shifts bounds how many shifts are divisible by `3`. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro a c S hc hPrime hDiv T
  let U := S.filter (fun p => 3 ∣ 1 + p)
  have hShifts : 3 ^ U.card ∣ ∏ p ∈ S, (1 + p) := by
    calc
      3 ^ U.card = ∏ _p ∈ U, (3 : ℕ) := by simp
      _ ∣ ∏ p ∈ U, (1 + p) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun _ hp => (Finset.mem_filter.mp hp).2
      _ ∣ ∏ p ∈ S, (1 + p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hProdNonzero : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hPrime p hp).ne_zero
  have hProdThree : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hPrime p hp).ne_zero)]
    calc
      _ = ∑ p ∈ S, (if p = 3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hp3 : p = 3
        · subst p
          simp [Nat.prime_three.factorization_self]
        · rw [if_neg hp3]
          exact Nat.factorization_eq_zero_of_not_dvd fun h =>
            hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hPrime p hp)).mp h).symm
      _ ≤ 1 := by
        by_cases h : 3 ∈ S <;> simp [h]
  have hTwoThree : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hU : U.card ≤ c.factorization 3 + 1 := by
    have h := (Nat.prime_three.pow_dvd_iff_le_factorization
      (mul_ne_zero (by positivity) hProdNonzero)).mp (hShifts.trans hDiv)
    rw [Nat.factorization_mul (by positivity) hProdNonzero,
      Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
      Finsupp.add_apply, hTwoThree, zero_add] at h
    exact h.trans (Nat.add_le_add_left hProdThree _)
  have hCover : T.filter (fun q => ¬ (q ∈ S ∧ q % 3 = 1)) ⊆
      insert 3 (Finset.range (c + 1) ∪ U) := by
    intro q hq
    obtain ⟨hqT, hqExcluded⟩ := Finset.mem_filter.mp hq
    by_cases hSmall : q ≤ c
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hqT
    have hqOne : q ≠ 1 := by omega
    have hqPrime : q.Prime := by
      rw [← hpq] at hqOne ⊢
      exact Nat.minFac_prime fun h => hqOne (by simp [h])
    have hqOddPart : q ∣ ordCompl[2] (1 + p) := by
      rw [← hpq]
      exact Nat.minFac_dvd _
    have hqTwo : q ≠ 2 := by
      intro h
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hqOddPart)
    have hqRhs : q ∣ 2 ^ (a + 1) * c * (∏ p ∈ S, p) :=
      hqOddPart.trans ((Nat.ordCompl_dvd (1 + p) 2).trans
        ((Finset.dvd_prod_of_mem (fun r => 1 + r) hp).trans hDiv))
    have hqS : q ∈ S := by
      rcases hqPrime.dvd_mul.mp hqRhs with hCore | hProd
      · rcases hqPrime.dvd_mul.mp hCore with hPow | hConst
        · exact (hqTwo ((Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp
            (hqPrime.dvd_of_dvd_pow hPow))).elim
        · exact (hSmall (Nat.le_of_dvd hc hConst)).elim
      · obtain ⟨r, hr, hqr⟩ := (hqPrime.prime.dvd_finsetProd_iff id).mp hProd
        rwa [(Nat.prime_dvd_prime_iff_eq hqPrime (hPrime r hr)).mp hqr]
    by_cases hqThree : q = 3
    · exact Finset.mem_insert.mpr (Or.inl hqThree)
    have hModZero : q % 3 ≠ 0 := by
      intro h
      exact hqThree ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqPrime).mp (by omega)).symm
    have hModOne : q % 3 ≠ 1 := fun h => hqExcluded ⟨hqS, h⟩
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, by omega⟩))
  calc
    _ ≤ (insert 3 (Finset.range (c + 1) ∪ U)).card := Finset.card_le_card hCover
    _ ≤ (Finset.range (c + 1) ∪ U).card + 1 := Finset.card_insert_le _ _
    _ ≤ c + c.factorization 3 + 5 := by
      have h := Finset.card_union_le (Finset.range (c + 1)) U
      rw [Finset.card_range] at h
      omega
