import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1
open scoped BigOperators

namespace Erdos1052SourceUniqueness

def primePowerProduct (n : ℕ) (s : Finset ℕ) : ℕ :=
  ∏ q ∈ s, q ^ n.factorization q

lemma primePowerProduct_ne_zero {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    primePowerProduct n s ≠ 0 := by
  unfold primePowerProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero

lemma primePowerProduct_factorization {n p : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) :
    (primePowerProduct n s).factorization p =
      if p ∈ s then n.factorization p else 0 := by
  calc
    (primePowerProduct n s).factorization p =
        ∑ q ∈ s, (q ^ n.factorization q).factorization p :=
      Nat.factorization_prod_apply (p := p) (S := s) (g := fun q => q ^ n.factorization q)
        (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero)
    _ = if p ∈ s then (p ^ n.factorization p).factorization p else 0 := by
      refine Finset.sum_eq_ite p ?_
      intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors (hs hq)).factorization_pow]
      simp only [Finsupp.single_apply, if_neg hqp]
    _ = _ := by
      by_cases hp : p ∈ s
      · simp only [if_pos hp, Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors (hs hp))]
      · simp only [if_neg hp]

lemma primePowerProduct_primeFactors {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ n.primeFactors) : (primePowerProduct n s).primeFactors = s := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, primePowerProduct_factorization hs]
  by_cases hp : p ∈ s
  · have hne : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support from hs hp)
    simp [hp, hne]
  · simp [hp]

lemma mem_unitaryImage {n d : ℕ} (hn : 0 < n) :
    d ∈ n.primeFactors.powerset.image (primePowerProduct n) ↔
      d ∣ n ∧ d.Coprime (n / d) := by
  constructor
  · intro hm
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hm
    have hs' : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have ht : n.primeFactors \ s ⊆ n.primeFactors := Finset.sdiff_subset
    have hs0 := primePowerProduct_ne_zero hs'
    have ht0 := primePowerProduct_ne_zero ht
    have hmul : primePowerProduct n (n.primeFactors \ s) * primePowerProduct n s = n := by
      unfold primePowerProduct
      rw [Finset.prod_sdiff hs']
      exact Nat.prod_factorization_pow_eq_self (ne_of_gt hn)
    have hquot : n / primePowerProduct n s = primePowerProduct n (n.primeFactors \ s) :=
      (congrArg (fun m : ℕ => m / primePowerProduct n s) hmul.symm).trans
        (Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hs0))
    refine ⟨⟨primePowerProduct n (n.primeFactors \ s), hmul.symm.trans (mul_comm _ _)⟩, ?_⟩
    rw [hquot, ← Nat.disjoint_primeFactors hs0 ht0,
      primePowerProduct_primeFactors hs', primePowerProduct_primeFactors ht]
    exact Finset.disjoint_left.mpr (fun _ hqs hqt => (Finset.mem_sdiff.mp hqt).2 hqs)
  · rintro ⟨hd, hc⟩
    refine Finset.mem_image.mpr
      ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd (ne_of_gt hn)), ?_⟩
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (ne_of_gt hn) hd
    have hmul : d * (n / d) = n := (mul_comm _ _).trans (Nat.div_mul_cancel hd)
    have he (q : ℕ) (hq : q ∈ d.primeFactors) :
        n.factorization q = d.factorization q := by
      have hnd : ¬ q ∣ n / d :=
        (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mp
          (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hq))
      calc
        n.factorization q = (d * (n / d)).factorization q :=
          congrArg (fun m : ℕ => m.factorization q) hmul.symm
        _ = d.factorization q + (n / d).factorization q :=
          Nat.factorization_mul_apply_of_coprime hc
        _ = d.factorization q := by
          rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    calc
      primePowerProduct n d.primeFactors = ∏ q ∈ d.primeFactors, q ^ d.factorization q :=
        Finset.prod_congr rfl fun q hq => by rw [he q hq]
      _ = d := Nat.prod_factorization_pow_eq_self hd0

lemma product_eq_twice {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n := by
  rcases hn with ⟨hsum, hnpos⟩
  let U := n.primeFactors.powerset.image (primePowerProduct n)
  have hU : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    change d ∈ n.primeFactors.powerset.image (primePowerProduct n) ↔
      d ∈ insert n (Erdos1052.properUnitaryDivisors n)
    rw [mem_unitaryImage hnpos, Finset.mem_insert]
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hd, hc⟩
      rcases lt_or_eq_of_le (Nat.le_of_dvd hnpos hd) with hlt | he
      · have hdpos : 0 < d :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (ne_of_gt hnpos) hd)
        exact Or.inr ⟨⟨hdpos, hlt⟩, hd, hc⟩
      · exact Or.inl he
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨dvd_rfl, by simp [Nat.div_self hnpos]⟩
      · exact ⟨hd, hc⟩
  have hnnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hinj : Set.InjOn (primePowerProduct n) (↑n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht he
    change s ∈ n.primeFactors.powerset at hs
    change t ∈ n.primeFactors.powerset at ht
    have h := congrArg Nat.primeFactors he
    rw [primePowerProduct_primeFactors (Finset.mem_powerset.mp hs),
      primePowerProduct_primeFactors (Finset.mem_powerset.mp ht)] at h
    exact h
  calc
    (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) =
        ∑ s ∈ n.primeFactors.powerset, primePowerProduct n s :=
      Finset.prod_one_add (f := fun q : ℕ => q ^ n.factorization q) _
    _ = ∑ d ∈ U, d := (Finset.sum_image (f := fun d : ℕ => d) hinj).symm
    _ = 2 * n := by rw [hU, Finset.sum_insert hnnot, hsum, two_mul]

end Erdos1052SourceUniqueness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n hn p hp hp2 he a ha b hb hda hdb
  by_contra hab
  let f : ℕ → ℕ := fun q => 1 + q ^ n.factorization q
  have hsub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ha
    · exact hb
  have hpab : p ^ 2 ∣ ∏ q ∈ ({a, b} : Finset ℕ), f q := by
    rw [Finset.prod_pair hab, pow_two]
    exact mul_dvd_mul hda hdb
  have hprod :
      (∏ q ∈ n.primeFactors \ ({a, b} : Finset ℕ), f q) *
        (∏ q ∈ ({a, b} : Finset ℕ), f q) = 2 * n :=
    (Finset.prod_sdiff hsub).trans (Erdos1052SourceUniqueness.product_eq_twice hn)
  have htwo : p ^ 2 ∣ 2 * n := by
    rw [← hprod]
    exact dvd_mul_of_dvd_right hpab _
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hcop : p.Coprime 2 := hprime.coprime_iff_not_dvd.mpr fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
  have hpn : p ^ 2 ∣ n := (hcop.pow_left 2).dvd_of_dvd_mul_left htwo
  have hnot := Nat.pow_succ_factorization_not_dvd (Nat.mem_primeFactors.mp hp).2.2 hprime
  exact hnot (by simpa only [he] using hpn)
