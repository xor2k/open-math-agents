import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2
import Mathlib

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2

theorem prod_eq (n : ℕ) (hn0 : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn0]
  simp [Finsupp.prod, Nat.support_factorization]

theorem unitary_inv (n d : ℕ) (hn0 : n ≠ 0) (hdn : d ∣ n) (hcop : d.Coprime (n / d)) :
    d = ∏ p ∈ d.primeFactors, p ^ (n.factorization p) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn0 (zero_dvd_iff.1 hdn)
  conv_lhs => rw [Nat.factorization_prod_pow_eq_self hd0 |>.symm]
  simp only [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have h0 : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    apply hpp.not_dvd_one
    rw [← Nat.Coprime.gcd_eq_one hcop]
    exact Nat.dvd_gcd hpd h
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
  have hn0' : n / d ≠ 0 := by
    intro h; rw [h] at hmul; exact hn0 (by simpa using hmul)
  have := congrArg (fun m => m.factorization p) hmul
  rw [Nat.factorization_mul hd0 hn0'] at this
  simp [h0] at this
  rw [this]

/-- Unitary divisors of `n` correspond to subsets of the prime factors. -/
theorem unitary_sum (n : ℕ) (hn0 : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) + 1) := by
  have hprod := prod_eq n hn0
  have key : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, p ^ (n.factorization p) := by
    refine Finset.sum_bij' (fun d _ => d.primeFactors)
      (fun s _ => ∏ p ∈ s, p ^ (n.factorization p)) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Finset.mem_powerset.2 (Nat.primeFactors_mono hd.1.1 hn0)
    · intro s hs
      have hs' := Finset.mem_powerset.1 hs
      have hdiv : (∏ p ∈ s, p ^ (n.factorization p)) ∣ n := by
        conv_rhs => rw [hprod]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs'
      have hpos : 0 < ∏ p ∈ s, p ^ (n.factorization p) :=
        Finset.prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (hs' hp)) _)
      have hq : n / (∏ p ∈ s, p ^ (n.factorization p))
          = ∏ p ∈ n.primeFactors \ s, p ^ (n.factorization p) := by
        have := Finset.prod_sdiff (f := fun p => p ^ (n.factorization p)) hs'
        rw [← hprod] at this
        exact Nat.div_eq_of_eq_mul_left hpos this.symm
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hdiv, hn0⟩, ?_⟩
      rw [hq]
      refine Nat.Coprime.prod_right (fun q hq' => Nat.Coprime.prod_left (fun p hp => ?_))
      have hp' := Nat.prime_of_mem_primeFactors (hs' hp)
      have hq'' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq').1
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq'').2 ?_)
      rintro rfl
      exact (Finset.mem_sdiff.1 hq').2 hp
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact (unitary_inv n d hn0 hd.1.1 hd.2).symm
    · intro s hs
      have hs' := Finset.mem_powerset.1 hs
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
        have h1 := hp.dvd_of_dvd_pow hpq
        have hqp := Nat.prime_of_mem_primeFactors (hs' hq)
        have h2 := (Nat.prime_dvd_prime_iff_eq hp hqp).1 h1
        rwa [h2]
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors (hs' hp)
        refine ⟨hpp, ?_, ?_⟩
        · refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hp)
          refine dvd_pow_self _ ?_
          exact (Nat.Prime.factorization_pos_of_dvd hpp hn0
            (Nat.dvd_of_mem_primeFactors (hs' hp))).ne'
        · refine Finset.prod_ne_zero_iff.2 (fun q hq => ?_)
          exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs' hq)).ne_zero
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact unitary_inv n d hn0 hd.1.1 hd.2
  rw [key, Finset.prod_add]
  simp

theorem perfect_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    2 * n = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) + 1) := by
  obtain ⟨hsum, hpos⟩ := hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [← unitary_sum n hn0]
  have hU : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · right
        have hle := Nat.le_of_dvd hpos hd
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
        exact ⟨⟨hd0, lt_of_le_of_ne hle hdn⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · simp [hn0, Nat.div_self hpos]
      · exact ⟨⟨hd, hn0⟩, hc⟩
  rw [hU, Finset.sum_insert, hsum]
  · ring
  · simp [Erdos1052.properUnitaryDivisors]

theorem main_H1 : H1 := by
  intro n S T hn
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    intro p hp
    have := Finset.mem_filter.1 hp
    exact ⟨Nat.prime_of_mem_primeFactors this.1, this.2⟩
  have hTS : T ⊆ S := Finset.filter_subset _ _
  constructor
  · rw [perfect_eq n hn]
    have hn0 : n ≠ 0 := hn.2.ne'
    calc ∏ p ∈ T, (p + 1)
        = ∏ p ∈ T, (p ^ (n.factorization p) + 1) := by
          refine Finset.prod_congr rfl (fun p hp => ?_)
          rw [(hS p (hTS hp)).2.2, pow_one]
      _ ∣ ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) + 1) := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
          intro p hp
          exact (Finset.mem_filter.1 (hTS hp)).1
  · refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq => ?_))
    obtain ⟨hqp, hq2, hq1⟩ := hS q hq
    have hpT := Finset.mem_filter.1 hp
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 ?_)
    intro hdvd
    have hp1 : p + 1 ≠ 0 := Nat.succ_ne_zero _
    have := hpT.2 q (Nat.mem_primeFactors.2 ⟨hqp, hdvd, hp1⟩)
    rcases this with h | h
    · exact hq2 h
    · omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2.H1 :=
  OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2.main_H1
