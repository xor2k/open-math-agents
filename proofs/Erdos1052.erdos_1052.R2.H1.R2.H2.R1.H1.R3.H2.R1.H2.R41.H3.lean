import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41
import Mathlib

/-!
# The largest prime factor of a unitary perfect number

The unitary divisor sum formula is adapted from
`Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R1.H2.R2.H2`.
-/

open Finset

private lemma prod_pf_pow (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

private lemma pf_prod (t : Finset ℕ) (e : ℕ → ℕ) (ht : ∀ p ∈ t, p.Prime ∧ e p ≠ 0) :
    (∏ p ∈ t, p ^ e p).primeFactors = t := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime ∧ e p ≠ 0 := fun p hp => ht p (mem_insert_of_mem hp)
    have hA := ht a (mem_insert_self a s)
    rw [prod_insert ha, Nat.primeFactors_mul, Nat.primeFactors_prime_pow hA.2 hA.1, ih hs]
    · rfl
    · exact pow_ne_zero _ hA.1.ne_zero
    · exact prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs p hp).1.ne_zero

private lemma cop_prod (s t : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hd : Disjoint s t) : Nat.Coprime (∏ p ∈ s, p ^ e p) (∏ q ∈ t, q ^ e q) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact Nat.coprime_pow_primes _ _ (hs p hp) (ht q hq) (fun h => disjoint_left.1 hd hp (h ▸ hq))

private lemma sum_unitary (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  set P := n.primeFactors
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ P, n.factorization p ≠ 0 := fun p hp =>
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  have hsplit : ∀ t ⊆ P, (∏ p ∈ P \ t, p ^ n.factorization p) * (∏ p ∈ t, p ^ n.factorization p) = n :=
    fun t ht => by rw [prod_sdiff ht, prod_pf_pow n hn]
  rw [Finset.prod_one_add]
  symm
  apply sum_nbij' (fun t => ∏ p ∈ t, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro t ht
    rw [mem_powerset] at ht
    have h := hsplit t ht
    have hpos : 0 < ∏ p ∈ t, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hPp p (ht hp)).pos _
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro_left _ h, hn⟩, ?_⟩
    rw [show n / ∏ p ∈ t, p ^ n.factorization p = ∏ p ∈ P \ t, p ^ n.factorization p by
      exact Nat.div_eq_of_eq_mul_left hpos h.symm]
    exact cop_prod t (P \ t) _ (fun p hp => hPp p (ht hp)) (fun p hp => hPp p (mem_sdiff.1 hp).1)
      disjoint_sdiff
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    rw [mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn
  · intro t ht
    rw [mem_powerset] at ht
    exact pf_prod t _ fun p hp => ⟨hPp p (ht hp), hPe p (ht hp)⟩
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hdn; exact Nat.eq_zero_of_zero_dvd hdn)
    conv_rhs => rw [← prod_pf_pow d hd0]
    apply prod_congr rfl
    intro p hp
    congr 1
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hdn
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
    have hkd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    rw [hkd] at hcop
    have hpk : ¬ p ∣ k := fun h => hpp.not_dvd_one
      (by rw [← Nat.Coprime.gcd_eq_one hcop]; exact Nat.dvd_gcd hpd h)
    rw [hk, Nat.factorization_mul hd0 hk0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]
  · intro t ht; rfl

private lemma proper_eq (n : ℕ) (hn : n ≠ 0) : Erdos1052.properUnitaryDivisors n =
    (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, ⟨h3, hn⟩, h4⟩
  · rintro ⟨hne, ⟨h3, -⟩, h4⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.pos_of_ne_zero hn),
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3) hne⟩, h3, h4⟩

private lemma sum_proper (n : ℕ) (hn : n ≠ 0) :
    n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [proper_eq n hn, add_sum_erase _ (fun i : ℕ => i) ?_, sum_unitary n hn]
  rw [mem_filter, Nat.mem_divisors, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨⟨dvd_rfl, hn⟩, Nat.coprime_one_right n⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hsum, hnpos⟩ := hn
  have hprod := sum_proper n hnpos.ne'
  rw [hsum, ← two_mul] at hprod
  have hPprime := Nat.prime_of_mem_primeFactors hP
  have hdvd : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
    hprod ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hdvd
  by_cases hr2 : r = 2
  · subst r
    left
    simpa [Nat.factorization_def n Nat.prime_two, add_comm] using hdiv
  · right
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hexp : n.factorization r ≠ 0 :=
      Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hr)
    by_contra h
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hdiv
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    have hP2 : P ≠ 2 := by omega
    have hrOdd := hrprime.eq_two_or_odd.resolve_left hr2
    have hPOdd := hPprime.eq_two_or_odd.resolve_left hP2
    have hPle := Nat.le_of_dvd (by omega : 0 < 1 + r) hdiv
    have heq : r = P := by omega
    rw [heq] at hdiv
    exact hPprime.not_dvd_one (by simpa using Nat.dvd_sub hdiv (dvd_refl P))
