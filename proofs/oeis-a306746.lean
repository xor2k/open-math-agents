import OMAStatements.S_oeis_a306746

open OMA.S_oeis_a306746

theorem OMA.solution : type_of% @OMA.S_oeis_a306746.main := by
  intro m horder
  obtain ⟨P, ⟨hprime, hclosed, hne, hlower, hupper⟩, hcard⟩ := horder.1
  let q := P.max' hne
  change m < 2 * q at hlower
  change q < m at hupper
  have hq : q ∈ P := P.max'_mem hne
  have hmax : ∀ r ∈ P, r ≤ q := fun r hr => P.le_max' r hr
  have hnontrivial : P.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, hp, hpq⟩ := hnontrivial.exists_ne q
  have hlt : p < q := lt_of_le_of_ne (hmax p hp) hpq
  have hpair : ({p, q} : Finset ℕ) = P := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
    · rw [Finset.card_pair hpq, hcard]
  obtain ⟨hprime_p, hndvd⟩ := hprime p hp
  have hp2 : 2 ≤ p := hprime_p.two_le
  have hpne2 : p ≠ 2 := by
    rintro rfl
    exact hndvd (dvd_mul_right 2 m)
  have hq4 : 4 ≤ q := by omega
  have hprod_ne : (∏ r ∈ P, (2 * m - r)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have := hmax r hr
    omega

  -- The only possible prime divisor of the smaller prime's complement is q.
  have hpow : ∃ e : ℕ, 2 * m - p = q ^ e := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro r hr hrdvd
    have hrmem : r ∈ P := hclosed (Nat.mem_primeFactors.mpr
      ⟨hr, hrdvd.trans (Finset.dvd_prod_of_mem (fun s => 2 * m - s) hp), hprod_ne⟩)
    rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hrmem
    rcases hrmem with hrp | hrq
    · subst r
      exact (hndvd ((Nat.dvd_sub_iff_left (by omega) (dvd_refl p)).mp hrdvd)).elim
    · exact hrq

  -- The maximum bounds put the complement strictly between q and q squared.
  have hgt : q < 2 * m - p := by omega
  have hlt' : 2 * m - p < 4 * q := by omega
  obtain ⟨e, he⟩ := hpow
  have he2 : 2 ≤ e := by
    by_contra! he2
    interval_cases e <;> simp at he <;> omega
  have hsq : q ^ 2 ≤ 2 * m - p := by
    rw [he]
    exact Nat.pow_le_pow_right (by omega) he2
  have hmul : 4 * q ≤ q ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q hq4
  exact (not_lt_of_ge (hmul.trans hsq)) hlt'
