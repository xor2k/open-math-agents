import OMAStatements.S_mo_38411

/-- The product of a finite set of primes has exactly those prime factors.
This lemma is adapted from `primeFactors_prod_of_primes` in
AgohGiuga.agoh_giuga.variants.isStrongGiuga_growth.lean. -/
private lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih =>
    have hp := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ t, q ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (ht q hq).ne_zero
    rw [Finset.prod_insert hpt, Nat.primeFactors_mul hp.ne_zero hprod_ne,
      hp.primeFactors, ih ht, Finset.singleton_union]

/-- Taking products gives a bijection from the `k`-element subsets of the prime divisors of `n`
to the divisors counted by the indicator. -/
theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  classical
  intro k n hn
  let eligible (d : ℕ) : Prop :=
    ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d
  let subsets := n.primeFactors.powersetCard k
  let product (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
  have primes {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
      ∀ p ∈ s, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors (hs hp)
  have himage : subsets.image product = n.divisors.filter eligible := by
    ext d
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      have hdvd : product s ∣ n :=
        (Finset.prod_dvd_prod_of_subset s n.primeFactors id hsub).trans
          (Nat.prod_primeFactors_dvd n)
      exact ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, s, hcard, primes hsub, rfl⟩
    · rintro ⟨hd, s, hcard, hs, rfl⟩
      have hsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne'
      rw [primeFactors_prod_of_primes hs] at hsub
      exact ⟨s, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, rfl⟩
  have hinj : Set.InjOn product ↑subsets := by
    intro s hs t ht heq
    have hsf : (product s).primeFactors = s :=
      primeFactors_prod_of_primes (primes (Finset.mem_powersetCard.mp hs).1)
    have htf : (product t).primeFactors = t :=
      primeFactors_prod_of_primes (primes (Finset.mem_powersetCard.mp ht).1)
    rw [← hsf, ← htf, heq]
  calc
    ∑ d ∈ n.divisors, OMA.S_mo_38411.lam k d =
        ∑ _d ∈ n.divisors.filter eligible, (1 : ℕ) := by
          simp only [Finset.sum_filter, OMA.S_mo_38411.lam, eligible]
    _ = (n.divisors.filter eligible).card := by simp
    _ = subsets.card := by rw [← himage, Finset.card_image_of_injOn hinj]
    _ = n.primeFactors.card.choose k := Finset.card_powersetCard _ _
