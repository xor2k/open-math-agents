import OMAStatements.S_oeis_a293858

theorem OMA.solution : type_of% @OMA.S_oeis_a293858.main := by
  intro goldbach m hm
  let succeeds (r : ℕ) : Prop := r.Prime ∧ (2 * m - r).Prime
  obtain ⟨a, b, ha, hb, hab⟩ := goldbach m hm
  have candidate : ∃ r ≤ m, succeeds r := by
    by_cases ham : a ≤ m
    · have hq : 2 * m - a = b := by omega
      exact ⟨a, ham, ha, hq.symm ▸ hb⟩
    · have hq : 2 * m - b = a := by omega
      exact ⟨b, by omega, hb, hq.symm ▸ ha⟩
  obtain ⟨r, hr_le, hr_succeeds⟩ := candidate
  let p := Nat.findGreatest succeeds m
  have hp_le : p ≤ m := Nat.findGreatest_le m
  have hp : succeeds p := Nat.findGreatest_spec hr_le hr_succeeds
  have hmax (r : ℕ) (hr_le : r ≤ m) (hr : succeeds r) : r ≤ p :=
    Nat.le_findGreatest hr_le hr
  have hp_prime : p.Prime := hp.1
  have hq_prime : (2 * m - p).Prime := hp.2

  -- The only consecutive primes start at two, which can succeed only at the midpoint.
  have hnext (hpm : p < m) : ¬ (p + 1).Prime := by
    intro hs
    rcases hp_prime.eq_two_or_odd with hp_two | hp_odd
    · rcases hq_prime.eq_two_or_odd with hq_two | hq_odd <;> omega
    · have hp_two_le := hp_prime.two_le
      rcases hs.eq_two_or_odd with hs_two | hs_odd <;> omega

  let failedPrimes := Nat.primesLE (m - 1) \ Nat.primesLE (p + 1)
  let failed := failedPrimes.sort (· ≥ ·)
  have hmem (r : ℕ) : r ∈ failed ↔ r.Prime ∧ p < r ∧ r < m := by
    simp only [failed, failedPrimes, Finset.mem_sort, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hr_le, hr_prime⟩, hr_not⟩
      have hpr : p + 1 < r := lt_of_not_ge fun h => hr_not ⟨h, hr_prime⟩
      exact ⟨hr_prime, by omega, by omega⟩
    · rintro ⟨hr_prime, hpr, hrm⟩
      refine ⟨⟨by omega, hr_prime⟩, ?_⟩
      rintro ⟨hr_le, _⟩
      have hr_eq : r = p + 1 := by omega
      exact hnext (hpr.trans hrm) (hr_eq ▸ hr_prime)

  refine ⟨p, failed, hp_prime, hp_le, hq_prime, failedPrimes.sortedGT_sort, hmem, ?_, ?_, ?_, ?_⟩
  · intro r hr hq
    obtain ⟨hr_prime, hpr, hrm⟩ := (hmem r).mp hr
    exact (not_le_of_gt hpr) (hmax r hrm.le ⟨hr_prime, hq⟩)
  · intro r hr_prime hr_le hq
    exact Nat.sub_le_sub_left (hmax r hr_le ⟨hr_prime, hq⟩) m
  · intro hm_prime
    have hm_succeeds : succeeds m := ⟨hm_prime, by simpa [two_mul] using hm_prime⟩
    have hpm : p = m := Nat.findGreatest_eq hm_succeeds
    refine ⟨hpm, List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro r hr
    obtain ⟨_, hpr, hrm⟩ := (hmem r).mp hr
    omega
  · change (failedPrimes.sort (· ≥ ·)).length = _
    rw [Finset.length_sort]
    change (Nat.primesLE (m - 1) \ Nat.primesLE (p + 1)).card = _
    rcases le_total (p + 1) (m - 1) with h | h
    · simp [Finset.card_sdiff_of_subset (Nat.primesLE_mono h)]
    · rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h), Finset.card_empty,
        Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h)]
