import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1
open scoped BigOperators

namespace Erdos1052Expansion

def successorProduct (a : ℕ) : ℕ :=
  a.factorization.prod fun p e => (if p = 2 then 1 else p + 1) ^ e

lemma successorProduct_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    successorProduct (a * b) = successorProduct a * successorProduct b := by
  simp only [successorProduct, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma successorProduct_prime {p : ℕ} (hp : Nat.Prime p) :
    successorProduct p = (if p = 2 then 1 else p + 1) := by
  simp [successorProduct, hp.factorization, Finsupp.prod_single_index]

lemma successorProduct_eq_prod (a : ℕ) :
    successorProduct a = ∏ p ∈ a.primeFactors.erase 2, (p + 1) ^ a.factorization p := by
  unfold successorProduct Finsupp.prod
  rw [Nat.support_factorization]
  calc
    _ = ∏ p ∈ a.primeFactors.erase 2,
        (if p = 2 then 1 else p + 1) ^ a.factorization p := by
      symm
      exact Finset.prod_erase a.primeFactors (a := 2)
        (f := fun p => (if p = 2 then 1 else p + 1) ^ a.factorization p) (by simp)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [if_neg (Finset.mem_erase.mp hp).1]

lemma factorization_split {a : ℕ} (ha : a ≠ 0) :
    2 ^ a.factorization 2 * (∏ p ∈ a.primeFactors.erase 2, p ^ a.factorization p) = a := by
  have herase : (Finsupp.erase 2 a.factorization).prod (fun p e => p ^ e) =
      ∏ p ∈ a.primeFactors.erase 2, p ^ a.factorization p := by
    unfold Finsupp.prod
    rw [Finsupp.support_erase, Nat.support_factorization]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Finsupp.erase_ne (Finset.mem_erase.mp hp).1]
  rw [← herase]
  calc
    _ = a.factorization.prod (fun p e => p ^ e) :=
      Finsupp.mul_prod_erase' a.factorization 2 (fun p e => p ^ e) (fun p => pow_zero p)
    _ = a := by
      first
      | exact Nat.prod_factorization_pow_eq_self ha
      | exact Nat.factorization_prod_pow_eq_self ha

lemma expansion_identity (T : ℕ →* ℕ) (hTwo : T 2 = 2)
    (hPrime : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ n : ℕ, 0 < n → T n ≠ 0 ∧ n * successorProduct (T n) = T n := by
  have hWeightTwo : successorProduct 2 = 1 := by
    simp [successorProduct_prime Nat.prime_two]
  intro m
  refine Nat.strongRecOn (motive := fun n =>
    0 < n → T n ≠ 0 ∧ n * successorProduct (T n) = T n) m ?_
  intro n ih hn
  by_cases h1 : n = 1
  · subst n
    simp [successorProduct, Finsupp.prod_zero_index]
  by_cases h2 : n = 2
  · subst n
    simp [hTwo, hWeightTwo]
  by_cases hp : Nat.Prime n
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
    have hnext : n + 1 = 2 * (k + 1) := by omega
    obtain ⟨hkT, hkI⟩ := ih (k + 1) (by omega) (by omega)
    have ht : T n = n * (2 * T (k + 1)) := by
      calc
        T n = n * T (1 + n) := hPrime n hp hn3
        _ = n * (2 * T (k + 1)) := by
          rw [Nat.add_comm 1 n, hnext, map_mul, hTwo]
    have hTk : 2 * T (k + 1) ≠ 0 := mul_ne_zero Nat.prime_two.ne_zero hkT
    refine ⟨ht.trans_ne (mul_ne_zero hp.ne_zero hTk), ?_⟩
    calc
      n * successorProduct (T n) =
          n * ((n + 1) * successorProduct (T (k + 1))) := by
        simp only [ht, successorProduct_mul hp.ne_zero hTk,
          successorProduct_mul Nat.prime_two.ne_zero hkT,
          successorProduct_prime hp, hWeightTwo, if_neg h2, one_mul]
      _ = n * (2 * T (k + 1)) := by rw [hnext, mul_assoc 2, hkI]
      _ = T n := ht.symm
  · obtain ⟨a, b, ha, hb, hab⟩ :=
      (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    have hab0 : a * b ≠ 0 := by
      rw [hab]
      exact Nat.ne_of_gt hn
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h => hab0 (by simp [h])
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => hab0 (by simp [h])
    obtain ⟨hTa, hA⟩ := ih a ha ha0
    obtain ⟨hTb, hB⟩ := ih b hb hb0
    have ht : T n = T a * T b := by rw [← hab, map_mul]
    refine ⟨ht.trans_ne (mul_ne_zero hTa hTb), ?_⟩
    calc
      n * successorProduct (T n) =
          (a * b) * (successorProduct (T a) * successorProduct (T b)) := by
        rw [ht, successorProduct_mul hTa hTb, hab]
      _ = (a * successorProduct (T a)) * (b * successorProduct (T b)) := by
        ac_rfl
      _ = T n := by rw [hA, hB, ← ht]

end Erdos1052Expansion

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2_H2_R1.H1 := by
  unfold H1
  intro T hTwo hPrime n hn
  obtain ⟨hT, hIdentity⟩ := Erdos1052Expansion.expansion_identity T hTwo hPrime n hn
  simpa only [Erdos1052Expansion.successorProduct_eq_prod] using
    hIdentity.trans (Erdos1052Expansion.factorization_split hT).symm
