import OMAStatements.S_mo_338182

open scoped BigOperators
open OMA.S_mo_338182

-- adapted from `G` in oeis-a399155.lean
private lemma greatestPrimeFactor_prime_dvd {n : ℕ} (hn : 1 < n) :
    (greatestPrimeFactor n).Prime ∧ greatestPrimeFactor n ∣ n := by
  have hmem : greatestPrimeFactor n ∈ n.primeFactors := by
    simpa [greatestPrimeFactor] using
      (Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn))
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem⟩

private lemma sumBelow_le_sub {n b : ℕ} (hperfect : Nat.Perfect n) (hdvd : b ∣ n)
    (hlt : b < n) : sumBelow n b ≤ n - b := by
  have hsubset : insert b (n.divisors.filter (· < b)) ⊆ n.properDivisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
    · obtain ⟨hd, hdb⟩ := Finset.mem_filter.mp hd
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hd, hdb.trans hlt⟩
  have hsum : (∑ d ∈ insert b (n.divisors.filter (· < b)), d) ≤
      ∑ d ∈ n.properDivisors, d := Finset.sum_le_sum_of_subset hsubset
  rw [Finset.sum_insert (by simp), hperfect.1] at hsum
  change b + sumBelow n b ≤ n at hsum
  omega

-- For squarefree odd n, each distinct prime contributes an even factor to the divisor sum.
private lemma radical_lt_of_odd_perfect {n : ℕ} (hodd : Odd n) (hperfect : Nat.Perfect n)
    (hone : 1 < n) (hnotprime : ¬ n.Prime) : squarefreeRadical n < n := by
  refine lt_of_le_of_ne (Nat.le_of_dvd hperfect.2 (Nat.prod_primeFactors_dvd n)) ?_
  intro heq
  have hcard : 2 ≤ n.primeFactors.card := by
    have hpos := (Nat.nonempty_primeFactors.mpr hone).card_pos
    by_contra! hlt
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    have hn : p = n := by simpa [squarefreeRadical, hp] using heq
    exact hnotprime (hn ▸ hpprime)
  have hprod : (∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 p) =
      ArithmeticFunction.sigma 1 n := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_prod_of_prime _
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
    exact congrArg (ArithmeticFunction.sigma 1) heq
  have hpowers : 2 ^ n.primeFactors.card ∣ ArithmeticFunction.sigma 1 n := by
    rw [← hprod, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    rw [ArithmeticFunction.sigma_one_apply, hpprime.divisors, Finset.sum_pair hpprime.ne_one.symm]
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hfour := (pow_dvd_pow (2 : ℕ) hcard).trans hpowers
  rw [ArithmeticFunction.sigma_one_apply,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperfect.2).mp hperfect] at hfour
  obtain ⟨k, hk⟩ := hodd
  omega

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n hodd hperfect
  have hn : 1 < n := by
    have hne : n ≠ 1 := by
      rintro rfl
      simpa using hperfect.1
    have := hperfect.2
    omega
  have hnotprime : ¬ n.Prime := by
    intro hp
    have : 1 = n := by simpa [hp.properDivisors] using hperfect.1
    omega
  obtain ⟨hgprime, hgdvd⟩ := greatestPrimeFactor_prime_dvd hn
  have hglt : greatestPrimeFactor n < n :=
    lt_of_le_of_ne (Nat.le_of_dvd hperfect.2 hgdvd) (fun h => hnotprime (h ▸ hgprime))
  have hrdvd : squarefreeRadical n ∣ n := Nat.prod_primeFactors_dvd n
  refine ⟨?_, sumBelow_le_sub hperfect hgdvd hglt, ?_,
    sumBelow_le_sub hperfect hrdvd (radical_lt_of_odd_perfect hodd hperfect hn hnotprime)⟩
  · have hsubset : insert 1 (n.primeFactors.filter (· < greatestPrimeFactor n)) ⊆
        n.divisors.filter (· < greatestPrimeFactor n) := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hperfect.2.ne', hgprime.one_lt⟩
      · obtain ⟨hd, hlt⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hd, hperfect.2.ne'⟩, hlt⟩
    have hnotmem : 1 ∉ n.primeFactors.filter (· < greatestPrimeFactor n) :=
      fun h => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).ne_one rfl
    have hsum := Finset.sum_le_sum_of_subset (f := id) hsubset
    rwa [Finset.sum_insert hnotmem] at hsum
  · refine Finset.sum_le_sum_of_subset (fun d hd => ?_)
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd.trans hrdvd, hperfect.2.ne'⟩, hlt⟩
