import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2_H3_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2_H3_R1
open scoped BigOperators

namespace OMA.Erdos1052Collision

def primePowerProduct (n : ℕ) (t : Finset ℕ) : ℕ :=
  ∏ p ∈ t, p ^ n.factorization p

lemma primePowerProduct_all {n : ℕ} (hn : n ≠ 0) :
    primePowerProduct n n.primeFactors = n := by
  unfold primePowerProduct
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  first
  | exact Nat.prod_factorization_pow_eq_self hn
  | exact Nat.factorization_prod_pow_eq_self hn
  | exact Nat.factorization_prod_pow_eq_self n hn

lemma primePowerProduct_ne_zero {n : ℕ} {t : Finset ℕ}
    (ht : t ⊆ n.primeFactors) : primePowerProduct n t ≠ 0 := by
  unfold primePowerProduct
  exact Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero

lemma factorization_primePowerProduct {n p : ℕ} {t : Finset ℕ}
    (ht : t ⊆ n.primeFactors) :
    (primePowerProduct n t).factorization p =
      if p ∈ t then n.factorization p else 0 := by
  have hoff : ∀ a ∈ t, a ≠ p → (a ^ n.factorization a).factorization p = 0 := by
    intro a ha hap
    rw [(Nat.prime_of_mem_primeFactors (ht ha)).factorization_pow]
    simp [Finsupp.single_apply, hap, Ne.symm hap]
  unfold primePowerProduct
  rw [Nat.factorization_prod_apply (fun a ha =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht ha)).ne_zero)]
  by_cases hp : p ∈ t
  · rw [if_pos hp, Finset.sum_eq_single_of_mem p hp hoff]
    exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors (ht hp))
  · rw [if_neg hp]
    exact Finset.sum_eq_zero fun a ha =>
      hoff a ha (fun h => hp (h ▸ ha))

lemma primeFactors_primePowerProduct {n : ℕ} {t : Finset ℕ}
    (ht : t ⊆ n.primeFactors) : (primePowerProduct n t).primeFactors = t := by
  apply Finset.ext
  intro p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff,
    factorization_primePowerProduct ht]
  by_cases hp : p ∈ t
  · have hpos := (Nat.prime_of_mem_primeFactors (ht hp)).factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp (ht hp)).2.2 (Nat.dvd_of_mem_primeFactors (ht hp))
    simp [hp, ne_of_gt hpos]
  · simp [hp]

lemma image_primePowerProduct {n : ℕ} (hn : 0 < n) :
    n.primeFactors.powerset.image (primePowerProduct n) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
  classical
  apply Finset.ext
  intro d
  constructor
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    have hsub := Finset.mem_powerset.mp ht
    have hzero := primePowerProduct_ne_zero hsub
    have hdvd : primePowerProduct n t ∣ n := by
      have h := Finset.prod_dvd_prod_of_subset t n.primeFactors
        (fun p => p ^ n.factorization p) hsub
      change primePowerProduct n t ∣ primePowerProduct n n.primeFactors at h
      rwa [primePowerProduct_all hn.ne'] at h
    have hle := Nat.le_of_dvd hn hdvd
    have hcop : (primePowerProduct n t).Coprime (n / primePowerProduct n t) := by
      by_contra hc
      obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpt : p ∈ t := by
        rw [← primeFactors_primePowerProduct hsub]
        exact Nat.mem_primeFactors.mpr ⟨hp, hp₁, hzero⟩
      have hquot : n / primePowerProduct n t ≠ 0 :=
        (Nat.div_pos hle (Nat.pos_of_ne_zero hzero)).ne'
      have hfac := congrArg (fun m : ℕ => m.factorization p) (Nat.mul_div_cancel' hdvd)
      change
        (primePowerProduct n t * (n / primePowerProduct n t)).factorization p =
          n.factorization p at hfac
      rw [Nat.factorization_mul hzero hquot, Finsupp.add_apply,
        factorization_primePowerProduct hsub, if_pos hpt] at hfac
      have hpos := hp.factorization_pos_of_dvd hquot hp₂
      omega
    apply Finset.mem_insert.mpr
    by_cases he : primePowerProduct n t = n
    · exact Or.inl he
    · right
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.pos_of_ne_zero hzero, lt_of_le_of_ne hle he⟩, hdvd, hcop⟩
  · intro hd
    have hu : d ∣ n ∧ d.Coprime (n / d) := by
      rcases Finset.mem_insert.mp hd with he | hproper
      · subst d
        exact ⟨dvd_rfl, by simp [Nat.div_self hn]⟩
      · simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter] at hproper
        exact hproper.2
    have hd0 : d ≠ 0 := by
      intro he
      subst d
      have hn0 : n = 0 := by simpa using hu.1
      exact hn.ne' hn0
    refine Finset.mem_image.mpr
      ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hu.1 hn.ne'), ?_⟩
    calc
      primePowerProduct n d.primeFactors = primePowerProduct d d.primeFactors := by
        unfold primePowerProduct
        apply Finset.prod_congr rfl
        intro p hp
        have hfac := Nat.factorization_eq_of_coprime_left hu.2
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
        rw [Nat.mul_div_cancel' hu.1] at hfac
        rw [hfac]
      _ = d := primePowerProduct_all hd0

lemma unitaryPerfect_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  classical
  change (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) = n ∧ 0 < n at h
  have hinj : Set.InjOn (primePowerProduct n) (↑n.primeFactors.powerset) := by
    intro t ht u hu he
    change t ∈ n.primeFactors.powerset at ht
    change u ∈ n.primeFactors.powerset at hu
    have hpf := congrArg Nat.primeFactors he
    rwa [primeFactors_primePowerProduct (Finset.mem_powerset.mp ht),
      primeFactors_primePowerProduct (Finset.mem_powerset.mp hu)] at hpf
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  calc
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∑ t ∈ n.primeFactors.powerset, primePowerProduct n t :=
      Finset.prod_one_add n.primeFactors
    _ = ∑ d ∈ n.primeFactors.powerset.image (primePowerProduct n), d := by
      symm
      exact Finset.sum_image hinj
    _ = 2 * n := by
      rw [image_primePowerProduct h.2, Finset.sum_insert hnot, h.1, two_mul]

lemma dvd_one_add_pow_odd {q x : ℕ} (h : q ∣ 1 + x) (k : ℕ) :
    q ∣ 1 + x ^ (2 * k + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hmul : q ∣ x * (1 + x) := dvd_mul_of_dvd_right h x
      apply (Nat.dvd_add_left hmul).mp
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add x (2 * k + 1) 2]
      have he :
          1 + x ^ (2 * k + 1) * x ^ 2 + x * (1 + x) =
            (1 + x ^ (2 * k + 1)) * x ^ 2 + (1 + x) := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left ih _) h

end OMA.Erdos1052Collision

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2_H3_R1.H1 := by
  intro n hn q hq hodd r hr s hs hrs d f k l he₁ he₂ hd hf
  have hr' : q ∣ 1 + r ^ n.factorization r := by
    rw [he₁, pow_mul]
    exact OMA.Erdos1052Collision.dvd_one_add_pow_odd hd k
  have hs' : q ∣ 1 + s ^ n.factorization s := by
    rw [he₂, pow_mul]
    exact OMA.Erdos1052Collision.dvd_one_add_pow_odd hf l
  have hsub : ({r, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hr
    · exact hs
  have hprod := Finset.prod_dvd_prod_of_subset ({r, s} : Finset ℕ) n.primeFactors
    (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hrs, OMA.Erdos1052Collision.unitaryPerfect_product hn] at hprod
  have hsq : q ^ 2 ∣ 2 * n :=
    (by simpa only [pow_two] using (mul_dvd_mul hr' hs') :
      q ^ 2 ∣ (1 + r ^ n.factorization r) * (1 + s ^ n.factorization s)).trans hprod
  have hcop : (q ^ 2).Coprime 2 :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hodd).pow_left 2
  exact hcop.dvd_of_dvd_mul_left hsq
