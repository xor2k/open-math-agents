import OMAStatements.S_mo_299073

open scoped BigOperators
open OMA.S_mo_299073 (surviving)

/-- Coprimality with the primorial means that every prime divisor exceeds the cutoff
(adapted from `coprime_primorial` in Erdos930.erdos_930.variants.consecutive_strong.lean). -/
private theorem coprime_primorial {m y : ℕ} :
    m.Coprime (primorial y) ↔ ∀ p, p.Prime → p ∣ m → y < p := by
  constructor
  · intro h p hp hpm
    by_contra! hpy
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpm (hp.dvd_primorial_iff.mpr hpy))
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpm hpy
    exact (not_le_of_gt (h p hp hpm)) (hp.dvd_primorial_iff.mp hpy)

private theorem coprime_primorial_iff_lt_minFac {m y : ℕ} (hm : 1 < m) :
    m.Coprime (primorial y) ↔ y < m.minFac := by
  rw [coprime_primorial]
  exact ⟨fun h => h _ (Nat.minFac_prime hm.ne') (Nat.minFac_dvd m),
    fun h _ hp hpm => h.trans_le (Nat.minFac_le_of_dvd hp.two_le hpm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  constructor
  · intro a x y
    let I := Finset.Icc 1 x
    let P := Finset.Ioc y (I.sup a)
    have hs : surviving a x y =
        (I.filter (fun n => 1 < a n)).filter (fun n => (a n).minFac ∈ P) := by
      ext n
      simp only [surviving, Finset.mem_filter, P, Finset.mem_Ioc]
      constructor
      · rintro ⟨hn, ha, hc⟩
        exact ⟨⟨hn, ha⟩, (coprime_primorial_iff_lt_minFac ha).mp hc,
          Finset.le_sup_of_le hn (Nat.minFac_le (Nat.zero_lt_of_lt ha))⟩
      · rintro ⟨⟨hn, ha⟩, hy, _⟩
        exact ⟨hn, ha, (coprime_primorial_iff_lt_minFac ha).mpr hy⟩
    rw [hs, ← Finset.sum_card_fiberwise_eq_card_filter]
    simp only [Finset.filter_filter, I, P]
  · intro x y S hS
    obtain ⟨p, hyp, hp⟩ := Nat.exists_infinite_primes (y + 1)
    have hcop : p.Coprime (primorial y) := by
      rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
      exact not_le_of_gt hyp
    refine ⟨fun n => if n ∈ S then p else 1, ?_, ?_, ?_⟩
    · intro n
      change 0 < (if n ∈ S then p else 1)
      split
      · exact hp.pos
      · exact Nat.one_pos
    · intro N
      refine ⟨max N (x + 1), le_max_left _ _, if_neg ?_⟩
      intro hn
      exact Nat.not_succ_le_self x ((le_max_right _ _).trans (Finset.mem_Icc.mp (hS hn)).2)
    · ext n
      by_cases hn : n ∈ S
      · simp only [surviving, Finset.mem_filter, hn, iff_true]
        exact ⟨hS hn, hp.one_lt, hcop⟩
      · simp [surviving, hn]
