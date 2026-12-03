import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-! The unitary divisors of `n > 0` correspond bijectively to subsets `t` of the prime factors
of `n`, via `t ↦ ∏_{p ∈ t} p ^ v_p(n)` with inverse `d ↦ d.primeFactors`. Expanding the product
`∏_p (1 + p ^ v_p(n))` over subsets gives the sum of all unitary divisors, which equals the sum
of the proper ones plus `n`. -/

namespace UnitaryProd

open Finset

/-- Unitary divisors of `n`. -/
def U (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))

lemma prod_sub (n : ℕ) (hn : 0 < n) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p) * ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p = n := by
  rw [mul_comm, Finset.prod_sdiff ht]
  exact Nat.prod_factorization_pow_eq_self hn.ne'

lemma pf_prod (n : ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors) :
    (∏ p ∈ t, p ^ n.factorization p).primeFactors = t := by
  ext q
  have hne : ∀ p ∈ t, p ^ n.factorization p ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
    have hpp := Nat.prime_of_mem_primeFactors (ht hp)
    have := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
    exact this ▸ hp
  · intro hq
    have hqp := Nat.prime_of_mem_primeFactors (ht hq)
    refine ⟨hqp, ?_, Finset.prod_ne_zero_iff.mpr hne⟩
    refine (dvd_pow_self q ?_).trans (Finset.dvd_prod_of_mem _ hq)
    have h := ht hq
    rw [← Nat.support_factorization] at h
    exact Finsupp.mem_support_iff.mp h

lemma coprime_pp (n : ℕ) (s t : Finset ℕ) (hs : s ⊆ n.primeFactors) (ht : t ⊆ n.primeFactors)
    (hd : Disjoint s t) :
    (∏ p ∈ s, p ^ n.factorization p).Coprime (∏ p ∈ t, p ^ n.factorization p) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.pow
  have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hd hp (h ▸ hq)
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs hp))
    (Nat.prime_of_mem_primeFactors (ht hq))).mpr hpq

lemma sum_U (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ U n, d = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_nbij' (fun t => ∏ p ∈ t, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rw [Finset.mem_powerset] at ht
    have hprod := prod_sub n hn t ht
    have hpos : 0 < ∏ p ∈ t, p ^ n.factorization p := by
      rcases Nat.eq_zero_or_pos (∏ p ∈ t, p ^ n.factorization p) with h | h
      · rw [h, zero_mul] at hprod; omega
      · exact h
    rw [U, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro _ hprod, hn.ne'⟩, ?_⟩
    have hq : n / ∏ p ∈ t, p ^ n.factorization p = ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p := by
      exact Nat.div_eq_of_eq_mul_left hpos (hprod.symm.trans (mul_comm _ _))
    rw [hq]
    exact coprime_pp n _ _ ht Finset.sdiff_subset Finset.disjoint_sdiff
  · intro d hd
    rw [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hd.1.2
  · intro t ht
    rw [Finset.mem_powerset] at ht
    exact pf_prod n t ht
  · intro d hd
    rw [U, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, hn0⟩, hcop⟩ := hd
    obtain ⟨k, hk⟩ := hdvd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hk; exact hn0 hk
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn0 hk
    have hkq : n / d = k := by rw [hk]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)
    rw [hkq] at hcop
    have heq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      rw [hk, Nat.factorization_mul hd0 hk0, Finsupp.add_apply]
      have : k.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpk
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have h1 : p = 1 := by
          have h2 := Nat.dvd_gcd hpd hpk
          rw [Nat.Coprime.gcd_eq_one hcop] at h2
          exact Nat.dvd_one.mp h2
        exact (Nat.prime_of_mem_primeFactors hp).ne_one h1
      omega
    show ∏ p ∈ d.primeFactors, p ^ n.factorization p = d
    rw [Finset.prod_congr rfl (fun p hp => by rw [heq p hp])]
    exact Nat.prod_factorization_pow_eq_self hd0

lemma U_eq (n : ℕ) (hn : 0 < n) : U n = insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_insert, Finset.mem_filter,
    Nat.mem_divisors, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hd, hn0⟩, hc⟩
    have hle := Nat.le_of_dvd hn hd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    by_cases h : d = n
    · exact Or.inl h
    · exact Or.inr ⟨⟨hpos, by omega⟩, hd, hc⟩
  · rintro (rfl | ⟨_, hd, hc⟩)
    · refine ⟨⟨dvd_refl _, hn.ne'⟩, ?_⟩
      rw [Nat.div_self hn]
      exact Nat.coprime_one_right _
    · exact ⟨⟨hd, hn.ne'⟩, hc⟩

lemma not_mem (n : ℕ) : n ∉ Erdos1052.properUnitaryDivisors n := by
  simp [Erdos1052.properUnitaryDivisors]

theorem main (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    rw [← sum_U n hn, U_eq n hn, Finset.sum_insert (not_mem n), h]
    ring
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    rw [← sum_U n hn, U_eq n hn, Finset.sum_insert (not_mem n)] at h
    omega

end UnitaryProd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1.H1
  exact UnitaryProd.main
