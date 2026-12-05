import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1
open scoped BigOperators

namespace Erdos1052SelectedPrimes

def primePowerProduct (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p ^ n.factorization p

lemma memPrimeFactors (n p : ℕ) :
    p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]

lemma filteredSupport {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (n.factorization.filter (fun p => p ∈ s)).support = s := by
  rw [Finsupp.support_filter, Nat.support_factorization]
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun hp => ⟨hs hp, hp⟩⟩

lemma productFactorization {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (primePowerProduct n s).factorization = n.factorization.filter (fun p => p ∈ s) := by
  have he : (n.factorization.filter (fun p => p ∈ s)).prod (fun p k => p ^ k) =
      primePowerProduct n s := by
    rw [Finsupp.prod_filter_index, filteredSupport hs, primePowerProduct]
  rw [← he]
  apply Nat.prod_pow_factorization_eq_self
  rw [filteredSupport hs]
  exact fun p hp => Nat.prime_of_mem_primeFactors (hs hp)

lemma productPrimeFactors {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (primePowerProduct n s).primeFactors = s := by
  rw [← Nat.support_factorization, productFactorization hs, filteredSupport hs]

lemma productNeZero {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    primePowerProduct n s ≠ 0 := by
  unfold primePowerProduct
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hp)).ne_zero

lemma fullProduct {n : ℕ} (hn : n ≠ 0) : primePowerProduct n n.primeFactors = n := by
  simpa only [primePowerProduct] using (Nat.prod_primeFactors_pow_factorization hn).symm

lemma productCoprime {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0)
    (hs : s ⊆ n.primeFactors) (hdvd : primePowerProduct n s ∣ n) :
    (primePowerProduct n s).Coprime (n / primePowerProduct n s) := by
  have hquot : n / primePowerProduct n s ≠ 0 := by
    intro hz
    have he := Nat.mul_div_cancel' hdvd
    rw [hz, mul_zero] at he
    exact hn he.symm
  apply (Nat.disjoint_primeFactors (productNeZero hs) hquot).mp
  rw [productPrimeFactors hs]
  apply Finset.disjoint_left.mpr
  intro p hp hmem
  have hz : (n / primePowerProduct n s).factorization p = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, productFactorization hs,
      Finsupp.filter_apply, if_pos hp, tsub_self]
  exact ((memPrimeFactors _ _).mp hmem) hz

lemma productOfUnitary {n d : ℕ} (hd : d ≠ 0) (hdvd : d ∣ n)
    (hcop : d.Coprime (n / d)) : primePowerProduct n d.primeFactors = d := by
  calc
    primePowerProduct n d.primeFactors = primePowerProduct d d.primeFactors := by
      unfold primePowerProduct
      refine Finset.prod_congr rfl fun p hp => ?_
      have he := Nat.factorization_eq_of_coprime_left hcop
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
      rw [Nat.mul_div_cancel' hdvd] at he
      rw [he]
    _ = d := fullProduct hd

lemma memProper {n d : ℕ} :
    d ∈ Erdos1052.properUnitaryDivisors n ↔
      (1 ≤ d ∧ d < n) ∧ d ∣ n ∧ d.Coprime (n / d) := by
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]

lemma unitaryProduct {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  have hnpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hnpos.ne'
  have himage : n.primeFactors.powerset.image (primePowerProduct n) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_insert]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hdvd : primePowerProduct n s ∣ n := by
        have h : primePowerProduct n s ∣ primePowerProduct n n.primeFactors :=
          Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p ^ n.factorization p) hs
        rwa [fullProduct hn0] at h
      rcases eq_or_lt_of_le (Nat.le_of_dvd hnpos hdvd) with he | hlt
      · exact Or.inl he
      · exact Or.inr (memProper.mpr
          ⟨⟨Nat.one_le_iff_ne_zero.mpr (productNeZero hs), hlt⟩,
            hdvd, productCoprime hn0 hs hdvd⟩)
    · rintro (he | hd)
      · subst d
        exact ⟨n.primeFactors, fun _ hp => hp, fullProduct hn0⟩
      · obtain ⟨⟨hdpos, _⟩, hdvd, hcop⟩ := memProper.mp hd
        exact ⟨d.primeFactors, Nat.primeFactors_mono hdvd hn0,
          productOfUnitary (Nat.one_le_iff_ne_zero.mp hdpos) hdvd hcop⟩
  have hinj : Set.InjOn (primePowerProduct n) (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (productPrimeFactors (Finset.mem_powerset.mp hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (productPrimeFactors (Finset.mem_powerset.mp ht)))
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n :=
    fun h => (lt_irrefl n) (memProper.mp h).1.2
  calc
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∑ s ∈ n.primeFactors.powerset, primePowerProduct n s := by
      simpa only [primePowerProduct] using
        (Finset.prod_one_add (f := fun p : ℕ => p ^ n.factorization p) n.primeFactors)
    _ = ∑ d ∈ n.primeFactors.powerset.image (primePowerProduct n), d :=
      (Finset.sum_image (f := fun d : ℕ => d) hinj).symm
    _ = 2 * n := by
      rw [himage, Finset.sum_insert hnot, hn.1, two_mul]

end Erdos1052SelectedPrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2_H2_R1.H1 := by
  intro n q hn hq T hT
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors
    ((Erdos1052SelectedPrimes.memPrimeFactors n q).mpr (by omega))
  have hpow : q ^ T.card ∣ 2 * n := by
    calc
      q ^ T.card = ∏ _p ∈ T, q := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) := by
        refine Finset.prod_dvd_prod_of_dvd _ _ ?_
        intro p hp
        rw [(hT p hp).2.1, pow_one]
        exact (hT p hp).2.2
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        Finset.prod_dvd_prod_of_subset T n.primeFactors
          (fun p => 1 + p ^ n.factorization p) (fun p hp => (hT p hp).1)
      _ = 2 * n := Erdos1052SelectedPrimes.unitaryProduct hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have htwo0 : (2 : ℕ) ≠ 0 := by norm_num
  have hbound := (hqprime.pow_dvd_iff_le_factorization (mul_ne_zero htwo0 hn0)).mp hpow
  rw [Nat.factorization_mul htwo0 hn0, Finsupp.add_apply] at hbound
  have htwo : (2 : ℕ).factorization q ≤ 1 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply]
    split <;> omega
  omega
