import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1
open scoped BigOperators

namespace Erdos1052UnitaryFactors

def factorProduct (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ q ∈ s, q ^ n.factorization q

lemma factorProduct_pos {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < factorProduct n s := by
  unfold factorProduct
  exact Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (hs hq)).pos _

lemma factorProduct_all {n : ℕ} (hn : n ≠ 0) :
    factorProduct n n.primeFactors = n := by
  unfold factorProduct
  rw [← Nat.prod_factorization_eq_prod_primeFactors (fun q e => q ^ e)]
  first
  | exact Nat.prod_factorization_pow_eq_self hn
  | exact Nat.factorization_prod_pow_eq_self hn

lemma primeFactors_factorProduct {n : ℕ} (s : Finset ℕ) :
    s ⊆ n.primeFactors → (factorProduct n s).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp [factorProduct]
  | @insert q s hq ih =>
      intro hs
      have hqn : q ∈ n.primeFactors := hs (Finset.mem_insert_self q s)
      have hsub : s ⊆ n.primeFactors := fun _ hr => hs (Finset.mem_insert.mpr (Or.inr hr))
      have hprime := Nat.prime_of_mem_primeFactors hqn
      have hexp : n.factorization q ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        simpa only [Nat.support_factorization] using hqn
      have hinsert : factorProduct n (insert q s) =
          q ^ n.factorization q * factorProduct n s := by
        simp only [factorProduct, Finset.prod_insert hq]
      rw [hinsert, Nat.primeFactors_mul (pow_ne_zero _ hprime.ne_zero)
        (ne_of_gt (factorProduct_pos hsub)), Nat.primeFactors_prime_pow hexp hprime, ih hsub] <;>
        ext r <;> simp

lemma factorProduct_injOn (n : ℕ) :
    Set.InjOn (factorProduct n) (↑n.primeFactors.powerset : Set (Finset ℕ)) := by
  intro s hs t ht heq
  change s ∈ n.primeFactors.powerset at hs
  change t ∈ n.primeFactors.powerset at ht
  have h := congrArg Nat.primeFactors heq
  rw [primeFactors_factorProduct s (Finset.mem_powerset.mp hs),
    primeFactors_factorProduct t (Finset.mem_powerset.mp ht)] at h
  exact h

lemma image_factorProduct {n : ℕ} (hn : 0 < n) :
    n.primeFactors.powerset.image (factorProduct n) =
      n.divisors.filter (fun d => d.Coprime (n / d)) := by
  ext d
  constructor
  · intro hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    have hsub := Finset.mem_powerset.mp hs
    have hcompl : n.primeFactors \ s ⊆ n.primeFactors :=
      fun _ h => (Finset.mem_sdiff.mp h).1
    have hmul : factorProduct n (n.primeFactors \ s) * factorProduct n s = n :=
      (Finset.prod_sdiff (f := fun q => q ^ n.factorization q) hsub).trans
        (factorProduct_all (ne_of_gt hn))
    have hpos := factorProduct_pos hsub
    have hdiv : n / factorProduct n s = factorProduct n (n.primeFactors \ s) :=
      Nat.div_eq_of_eq_mul_left hpos hmul.symm
    have hdvd : factorProduct n s ∣ n :=
      ⟨factorProduct n (n.primeFactors \ s), hmul.symm.trans (mul_comm _ _)⟩
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, ne_of_gt hn⟩, ?_⟩
    rw [hdiv]
    apply (Nat.disjoint_primeFactors (ne_of_gt hpos) (ne_of_gt (factorProduct_pos hcompl))).mp
    rw [primeFactors_factorProduct s hsub,
      primeFactors_factorProduct (n.primeFactors \ s) hcompl]
    exact Finset.disjoint_left.mpr fun _ hq hqc => (Finset.mem_sdiff.mp hqc).2 hq
  · intro hd
    obtain ⟨hdmem, hcop⟩ := Finset.mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hdmem).1
    have hdpos := Nat.pos_of_dvd_of_pos hdvd hn
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    refine Finset.mem_image.mpr
      ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd (ne_of_gt hn)), ?_⟩
    calc
      factorProduct n d.primeFactors = factorProduct d d.primeFactors := by
        unfold factorProduct
        apply Finset.prod_congr rfl
        intro q hq
        have h := Nat.factorization_eq_of_coprime_left hcop
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq)
        rw [hmul] at h
        rw [h]
      _ = d := factorProduct_all (ne_of_gt hdpos)

lemma divisors_filter_eq_insert {n : ℕ} (hn : 0 < n) :
    n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
    Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hcop⟩
    by_cases h : d = n
    · exact Or.inl h
    · exact Or.inr
        ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn, lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) h⟩,
          hdvd, hcop⟩
  · rintro (rfl | ⟨_, hdvd, hcop⟩)
    · exact ⟨⟨dvd_rfl, ne_of_gt hn⟩, by simp [Nat.div_self hn]⟩
    · exact ⟨⟨hdvd, ne_of_gt hn⟩, hcop⟩

end Erdos1052UnitaryFactors

open Erdos1052UnitaryFactors

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H1_R1.H1 := by
  intro n hperfect p hp
  obtain ⟨hsum, hn⟩ := hperfect
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hprod : (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n := by
    calc
      (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) =
          ∑ s ∈ n.primeFactors.powerset, factorProduct n s := Finset.prod_add_one _
      _ = ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d := by
        rw [← image_factorProduct hn]
        exact (Finset.sum_image (f := fun d : ℕ => d) (factorProduct_injOn n)).symm
      _ = 2 * n := by
        rw [divisors_filter_eq_insert hn, Finset.sum_insert hnot, hsum, two_mul]
  rw [← hprod]
  exact Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q + 1) hp
