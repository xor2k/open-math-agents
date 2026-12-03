import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

private lemma sum_unitaryDivisors_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powerset] at ht
    have hn0 : n ≠ 0 := hn.ne'
    have hsplit : (∏ p ∈ t, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ t, p ^ n.factorization p) = n := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht]
      exact Nat.prod_factorization_pow_eq_self hn0
    set d := ∏ p ∈ t, p ^ n.factorization p
    set e := ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p
    have hdvd : d ∣ n := ⟨e, hsplit.symm⟩
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.pos_of_mem_primeFactors (ht hp)) _
    have hd_le : d ≤ n := Nat.le_of_dvd hn hdvd
    have hdiv : n / d = e := by
      rw [← hsplit, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime e := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (ht hp)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)
      have hpq : p ≠ q := fun h => by
        subst h
        exact (Finset.mem_sdiff.mp hq).2 hp
      exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd_pos, hd_le⟩, hdvd, hdiv ▸ hcop⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_powerset] at ht₁ ht₂
    ext p
    constructor
    · intro hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (ht₁ hp)
      have hp_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hn.ne' (Nat.dvd_of_mem_primeFactors (ht₁ hp))
      have hpdvd : p ∣ ∏ q ∈ t₂, q ^ n.factorization q := by
        rw [← heq]
        exact dvd_trans (dvd_pow_self p hp_pos.ne')
          (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp)
      obtain ⟨q, hq, hpdvdq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hpdvd
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (ht₂ hq)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.prime.dvd_of_dvd_pow hpdvdq)
      exact hpq ▸ hq
    · intro hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (ht₂ hp)
      have hp_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr hn.ne' (Nat.dvd_of_mem_primeFactors (ht₂ hp))
      have hpdvd : p ∣ ∏ q ∈ t₁, q ^ n.factorization q := by
        rw [heq]
        exact dvd_trans (dvd_pow_self p hp_pos.ne')
          (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp)
      obtain ⟨q, hq, hpdvdq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hpdvd
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (ht₁ hq)
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.prime.dvd_of_dvd_pow hpdvdq)
      exact hpq ▸ hq
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd_pos, _⟩, hdvd, hcop⟩
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro p hp
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd, hn.ne'⟩
    · have hd0 : d ≠ 0 := Nat.ne_of_gt hd_pos
      have hdiv0 : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn hdvd) hd_pos)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hnot : ¬ p ∣ n / d := fun h => by
              have h1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
              rw [hcop] at h1
              exact hp_pr.not_dvd_one h1
            have hfac : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
            rw [← hmul, Nat.factorization_mul hd0 hdiv0, Finsupp.add_apply, hfac, add_zero]
        _ = d := Nat.prod_factorization_pow_eq_self hd0
  · intro t _
    rfl

private lemma prod_one_add_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rcases hn with ⟨hsum, hpos⟩
  rw [← sum_unitaryDivisors_eq_prod hpos]
  have hunion : {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)} =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hdvd, hcop⟩
      rcases eq_or_lt_of_le hdn with hdn_eq | hlt
      · left; exact hdn_eq
      · right; exact ⟨⟨hd1, hlt⟩, hdvd, hcop⟩
    · rintro (hd_eq | ⟨⟨hd1, hlt⟩, hdvd, hcop⟩)
      · rw [hd_eq]
        exact ⟨⟨hpos, le_rfl⟩, dvd_refl n, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨hd1, hlt.le⟩, hdvd, hcop⟩
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hunion, Finset.sum_insert hn_not_mem, hsum, two_mul]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro n hn ha
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hfac_padic : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n (by norm_num)
  have hsum_fac :
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
        n.factorization 2 + 1 := by
    have ha' : 0 < n.factorization 2 := hfac_padic ▸ ha
    have h2mem : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨by norm_num, ?_, hn0⟩
      exact (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mpr ha'
    have hprod := prod_one_add_eq_two_mul hn
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem] at hprod
    have hfac := congrArg (fun x => x.factorization 2) hprod
    have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply] at hfac
    have hodd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have heven : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha'.ne'
      omega
    rw [hodd, zero_add] at hfac
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply] at hfac
    rw [hfac, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply]
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self (by norm_num)
    omega
  refine ⟨hfac_padic, hsum_fac, ?_⟩
  rw [← hsum_fac]
  have hcard :
      (n.primeFactors.erase 2).card +
          ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card =
        ∑ p ∈ n.primeFactors.erase 2,
          (1 + if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Finset.card_filter]
    simp
  rw [hcard]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.erase_subset 2 _ hp)
  have hp_odd : p % 2 = 1 := by
    rcases hp_pr.eq_two_or_odd with rfl | h
    · exact absurd rfl hp_ne2
    · exact h
  have hpow_odd : (p ^ n.factorization p) % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd, one_pow]
    norm_num
  have hdvd2 : 2 ∣ 1 + p ^ n.factorization p := by omega
  have hne0 : 1 + p ^ n.factorization p ≠ 0 := by positivity
  have h1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd (by norm_num) hne0 hdvd2
  split_ifs with hP
  · rcases hP with ⟨hp4, m, hm⟩
    have hpow4 : (p ^ n.factorization p) % 4 = 3 := by
      rw [hm, Nat.pow_mod, hp4, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod (3 ^ 2) m 4]
      norm_num
    have hdvd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hne0).mp hdvd4
  · exact h1
