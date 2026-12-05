import OMAStatements.S_mo_362492
open OMA.S_mo_362492

lemma mo362492_factor_not_dvd {n p : ℕ} (hp : p.Prime) : ¬ p ∣ factor n p := by
  unfold factor
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]
  intro h
  have h₁ : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_right p _)).mpr h
  exact hp.ne_one (Nat.dvd_one.mp h₁)

lemma mo362492_prod_factors {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, factor n p) = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hn]
  unfold Finsupp.prod
  rw [Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  change factor n p = ArithmeticFunction.sigma 1 (p ^ n.factorization p)
  rw [ArithmeticFunction.sigma_apply_prime_pow (Nat.mem_primeFactors.mp hp).1]
  simp [factor]

theorem OMA.solution : type_of% @OMA.S_mo_362492.main := by
  classical
  intro n _ hperfect
  have hn : n ≠ 0 := Nat.ne_of_gt hperfect.2
  have hn₁ : n ≠ 1 := by
    rintro rfl
    simp [Nat.Perfect] at hperfect
  have hfull : n.primeFactors.card ∈ feasibleSizes n := by
    refine ⟨n.primeFactors, Finset.Subset.rfl, rfl, ?_⟩
    rw [mo362492_prod_factors hn, ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self, hperfect.1]
    exact dvd_trans (Nat.prod_primeFactors_dvd n) (dvd_add (dvd_refl n) (dvd_refl n))
  have hprimeDvd {p : ℕ} (hp : p ∈ n.primeFactors) : p ∣ radical n := by
    unfold radical
    exact Finset.dvd_prod_of_mem _ hp
  have hlower : ∀ k ∈ feasibleSizes n, 2 ≤ k := by
    rintro k ⟨S, hS, rfl, hdiv⟩
    by_contra! hsmall
    have hc : S.card = 0 ∨ S.card = 1 := by omega
    rcases hc with hzero | hone
    · have hSzero := Finset.card_eq_zero.mp hzero
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn₁
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
      have h : p ∣ 1 := by simpa [hSzero] using dvd_trans (hprimeDvd hmem) hdiv
      exact hp.ne_one (Nat.dvd_one.mp h)
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hone
      have hmem : p ∈ n.primeFactors := hS (Finset.mem_singleton_self p)
      have h : p ∣ factor n p := by simpa using dvd_trans (hprimeDvd hmem) hdiv
      exact mo362492_factor_not_dvd (Nat.mem_primeFactors.mp hmem).1 h
  have hex : ∃ k, k ∈ feasibleSizes n := ⟨_, hfull⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, ?_⟩, hlower _ (Nat.find_spec hex),
    Nat.find_min' hex hfull⟩
  intro k hk
  exact Nat.find_min' hex hk
