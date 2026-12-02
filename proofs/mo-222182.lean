import OMAStatements.S_mo_222182

open OMA.S_mo_222182
open Filter Finset
open scoped Topology

private lemma proper_divisor_le {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (hne : d ≠ n) :
    d ≤ n / n.minFac := by
  obtain ⟨k, hk⟩ := hd
  have hk₂ : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  have hmin := Nat.minFac_le_of_dvd hk₂ (show k ∣ n from ⟨d, by simpa [mul_comm] using hk⟩)
  apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).2
  calc
    d * n.minFac ≤ d * k := Nat.mul_le_mul_left d hmin
    _ = n := hk.symm

private lemma candidate_admissible (M N : ℕ) : Admissible M N (candidate M N) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro a ha b hb hab
  obtain ⟨ha, haM⟩ := mem_filter.mp (mem_coe.mp ha)
  obtain ⟨hb, hbM⟩ := mem_filter.mp (mem_coe.mp hb)
  by_cases h : a.gcd b = a
  · have h' : a.gcd b ≠ b := fun he => hab (h.symm.trans he)
    exact (proper_divisor_le (mem_Icc.mp hb).1 (Nat.gcd_dvd_right a b) h').trans hbM
  · exact (proper_divisor_le (mem_Icc.mp ha).1 (Nat.gcd_dvd_left a b) h).trans haM

-- The least divisor above the bound has no proper divisor above the bound.
private lemma exists_representative {M : ℕ} (hM : 0 < M) (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ d ∣ n ∧ d / d.minFac ≤ M ∧ (d = n ∨ M < d) := by
  by_cases h : M < n
  · have hex : ∃ d : ℕ, M < d ∧ d ∣ n := ⟨n, h, dvd_rfl⟩
    let d := Nat.find hex
    have hd : M < d ∧ d ∣ n := Nat.find_spec hex
    have hdpos : 0 < d := by omega
    have hdne : d ≠ 1 := by omega
    refine ⟨d, hdpos, hd.2, ?_, Or.inr hd.1⟩
    by_contra! hquot
    have hle : d ≤ d / d.minFac :=
      Nat.find_min' hex ⟨hquot, (Nat.div_dvd_of_dvd (Nat.minFac_dvd d)).trans hd.2⟩
    exact (Nat.not_lt_of_ge hle) (Nat.div_lt_self hdpos (Nat.minFac_prime hdne).one_lt)
  · exact ⟨n, hn, dvd_rfl, (Nat.div_le_self _ _).trans (Nat.le_of_not_gt h), Or.inl rfl⟩

private lemma card_le_extremal {M N : ℕ} {A : Finset ℕ} (hM : 0 < M) (hA : Admissible M N A) :
    A.card ≤ extremal M N := by
  classical
  have hex (n : ℕ) (hn : n ∈ A) := exists_representative hM n (mem_Icc.mp (hA.1 hn)).1
  let f (n : ℕ) := if hn : n ∈ A then (hex n hn).choose else 0
  have hf (n : ℕ) (hn : n ∈ A) :
      0 < f n ∧ f n ∣ n ∧ f n / (f n).minFac ≤ M ∧ (f n = n ∨ M < f n) := by
    simpa only [f, dif_pos hn] using (hex n hn).choose_spec
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hdpos, hdvd, hquot, _⟩ := hf n (mem_coe.mp hn)
    obtain ⟨hnpos, hnN⟩ := mem_Icc.mp (hA.1 (mem_coe.mp hn))
    have hdN := (Nat.le_of_dvd hnpos hdvd).trans hnN
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hdN⟩, hquot⟩)
  · intro a ha b hb he
    by_contra hab
    obtain ⟨_, hda, _, hfa⟩ := hf a (mem_coe.mp ha)
    obtain ⟨_, hdb, _, hfb⟩ := hf b (mem_coe.mp hb)
    have hle : f a ≤ M := by
      apply le_trans _ (hA.2 ha hb hab)
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (hA.1 (mem_coe.mp ha))).1)
        (Nat.dvd_gcd hda (he.symm ▸ hdb))
    have ea := hfa.resolve_right (Nat.not_lt_of_ge hle)
    have eb := hfb.resolve_right (Nat.not_lt_of_ge (he ▸ hle))
    exact hab (ea.symm.trans (he.trans eb))

private lemma exists_large_prime_sum (B : ℝ) :
    ∃ P : ℕ, B < ∑ p ∈ P.primesLE, (1 : ℝ) / p := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := B)
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _) ?_
  intro n
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
  change ∑ p ∈ n.primesBelow, (1 : ℝ) / p ≤ B
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro p hp
      obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesLE.mpr ⟨hlt.le, hprime⟩)
    (fun _ _ _ => by positivity)).trans (h n)

private lemma exists_small_totient_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, ((primorial P).totient : ℝ) / primorial P < ε := by
  obtain ⟨P, hP⟩ := exists_large_prime_sum (-Real.log ε)
  refine ⟨P, ?_⟩
  have hprod :
      ((primorial P).totient : ℝ) = (primorial P : ℝ) *
        ∏ p ∈ P.primesLE, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors (primorial P)
    rw [primeFactors_primorial] at h
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) h
  rw [hprod, mul_div_cancel_left₀ _ (by exact_mod_cast primorial_ne_zero P)]
  calc
    (∏ p ∈ P.primesLE, (1 - (p : ℝ)⁻¹)) ≤
        ∏ p ∈ P.primesLE, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
        exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
      · intro p _
        simpa only [one_div] using Real.one_sub_le_exp_neg ((p : ℝ)⁻¹)
    _ = Real.exp (-(∑ p ∈ P.primesLE, (1 : ℝ) / p)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < ε := by
      rw [← Real.exp_log hε, Real.exp_lt_exp]
      linarith

-- A candidate is at most P * M or is coprime to the product of primes up to P.
private lemma card_bound (M N P : ℕ) :
    extremal M N ≤ P * M + (primorial P).totient * (N / primorial P + 1) := by
  let Q := primorial P
  let C := (Ico 1 (1 + N)).filter (fun n : ℕ => Q.Coprime n)
  have hc : candidate M N ⊆ Icc 1 (P * M) ∪ C := by
    intro n hn
    obtain ⟨hn, hquot⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hnN⟩ := mem_Icc.mp hn
    apply mem_union.mpr
    by_cases h : n.minFac ≤ P
    · left
      apply mem_Icc.mpr
      refine ⟨hn₁, ?_⟩
      calc
        n = n / n.minFac * n.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
        _ ≤ M * P := Nat.mul_le_mul hquot h
        _ = P * M := Nat.mul_comm _ _
    · right
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hn₁, by omega⟩, ?_⟩
      by_contra hnQ
      obtain ⟨p, hp, hpQ, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnQ
      exact h ((Nat.minFac_le_of_dvd hp.two_le hpn).trans (hp.dvd_primorial_iff.mp hpQ))
  calc
    extremal M N ≤ (Icc 1 (P * M) ∪ C).card := card_le_card hc
    _ ≤ (Icc 1 (P * M)).card + C.card := card_union_le _ _
    _ ≤ P * M + Q.totient * (N / Q + 1) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.add_le_add_left (Nat.Ico_filter_coprime_le 1 N (primorial_ne_zero P)) _

theorem OMA.solution : type_of% @OMA.S_mo_222182.main := by
  constructor
  · intro M N hM
    refine ⟨⟨candidate M N, candidate_admissible M N, rfl⟩, ?_⟩
    rintro k ⟨A, hA, rfl⟩
    exact card_le_extremal hM hA
  · intro M hM
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun N => ha.trans_le (by positivity)
    · intro ε hε
      obtain ⟨P, hP⟩ := exists_small_totient_ratio (half_pos hε)
      let Q := primorial P
      have hQ : (0 : ℝ) < Q := by exact_mod_cast primorial_pos P
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hrest : Tendsto (fun N : ℕ =>
          (P : ℝ) * ((M N : ℝ) / N) + (Q.totient : ℝ) / N) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero, div_eq_mul_inv] using
          (hM.const_mul (P : ℝ)).add (hinv.const_mul (Q.totient : ℝ))
      filter_upwards [(tendsto_order.mp hrest).2 (ε / 2) (half_pos hε),
        eventually_gt_atTop (0 : ℕ)] with N hN hNpos
      have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hbound :
          (extremal (M N) N : ℝ) ≤
            (P : ℝ) * M N + (Q.totient : ℝ) * ((N / Q : ℕ) + 1) := by
        exact_mod_cast card_bound (M N) N P
      have hdiv : ((N / Q : ℕ) : ℝ) ≤ N / (Q : ℝ) := Nat.cast_div_le
      calc
        (extremal (M N) N : ℝ) / N ≤
            ((P : ℝ) * M N + (Q.totient : ℝ) * ((N : ℝ) / Q + 1)) / N := by
          refine div_le_div_of_nonneg_right (hbound.trans ?_) hNreal.le
          gcongr
        _ = (Q.totient : ℝ) / Q +
            ((P : ℝ) * ((M N : ℝ) / N) + (Q.totient : ℝ) / N) := by
          field_simp [hNreal.ne', hQ.ne']
          ring
        _ < ε := by
          change (Q.totient : ℝ) / Q < ε / 2 at hP
          linarith
