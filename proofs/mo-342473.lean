import OMAStatements.S_mo_342473
open OMA.S_mo_342473
open Filter
open scoped BigOperators Topology

private def moD (n : ℕ) := n.divisors.card
private def moP (n : ℕ) := (Finset.Icc 0 n).filter Nat.Prime

private lemma mo_mul {a b : ℕ} (h : a.Coprime b) :
    moD (a * b) = moD a * moD b := by
  simpa only [ArithmeticFunction.sigma_zero_apply, moD] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h

private lemma mo_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    moD (p ^ e) = e + 1 := by
  simp [moD, Nat.divisors_prime_pow hp]

private lemma mo_theta (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ moP n, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_Icc]
  simp [moP]

private lemma mo_analytic :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * n ≤ ((moP n).card : ℝ) * Real.log n ∧
      ((moP n).card : ℝ) * Real.log n ≤ C * n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε := Real.log 2 / 32
  have he : 0 < ε := by dsimp [ε]; positivity
  have hl := Real.isLittleO_log_id_atTop.def he
  have hs : Tendsto Real.sqrt atTop atTop := Real.tendsto_sqrt_atTop
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (hs.comp hn).eventually hl
  have h₂ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    hn.atTop_add tendsto_const_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and (h₂.eventually hl))
  refine ⟨Real.log 2 / 2, 2 * Real.log 4 + 12 * ε, by positivity, by positivity,
    max N 2, ?_⟩
  intro n hn'
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnr : (1 : ℝ) ≤ n := by linarith
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hn0
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hnr)
  have hNn := hN n (by omega)
  have hlogs : Real.log (Real.sqrt (n : ℝ)) ≤ ε * Real.sqrt n := by
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.log_nonneg hs1)] using hNn.1
  have hlogn : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    nth_rw 1 [← hsq]
    rw [Real.log_pow]
    norm_num
  have herr : Real.sqrt (n : ℝ) * Real.log n ≤ 2 * ε * n := by
    rw [hlogn]
    nlinarith [mul_le_mul_of_nonneg_left hlogs (Real.sqrt_nonneg (n : ℝ))]
  have hl1 : Real.log ((n : ℝ) + 1) ≤ ε * ((n : ℝ) + 1) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity),
      abs_of_nonneg (Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith))] using hNn.2
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnr
  have htlo := Chebyshev.theta_ge n
  have hthi := (Chebyshev.theta_le_psi (n : ℝ)).trans (Chebyshev.psi_le hnr)
  rw [mo_theta] at htlo hthi
  constructor
  · have hh : (∑ p ∈ moP n, Real.log (p : ℝ)) ≤ ((moP n).card : ℝ) * Real.log n := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      exact Real.log_le_log (by exact_mod_cast hp'.pos) (by exact_mod_cast hpn)
    dsimp [ε] at herr hl1 ⊢
    linarith [mul_nonneg hlog2.le (show 0 ≤ (n : ℝ) - 1 by linarith)]
  · let S : Finset ℕ := (moP n).filter fun (p : ℕ) => (p : ℝ) ≤ Real.sqrt n
    let T : Finset ℕ := (moP n).filter fun (p : ℕ) => ¬ (p : ℝ) ≤ Real.sqrt n
    have hc : S.card + T.card = (moP n).card := by
      exact Finset.card_filter_add_card_filter_not _
    have hS : (S.card : ℝ) ≤ Real.sqrt n + 1 := by
      have hh : S ⊆ Finset.range (⌊Real.sqrt (n : ℝ)⌋₊ + 1) := by
        intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr (Finset.mem_filter.mp hp).2))
      have hc' := Finset.card_le_card hh
      simp only [Finset.card_range] at hc'
      have hh' : (S.card : ℝ) ≤ (⌊Real.sqrt (n : ℝ)⌋₊ : ℕ) + 1 := by exact_mod_cast hc'
      linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
    have hT : (T.card : ℝ) * Real.log n ≤ 2 * ∑ p ∈ moP n, Real.log (p : ℝ) := by
      have hsum : (∑ _p ∈ T, Real.log (n : ℝ)) ≤ ∑ p ∈ T, 2 * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [hlogn]
        linarith [Real.log_le_log (by linarith : 0 < Real.sqrt (n : ℝ))
          (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2))]
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
      apply hsum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    have hS' := mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 2 * Real.sqrt n by linarith) hlog0
    have hc' : (S.card : ℝ) + T.card = (moP n).card := by exact_mod_cast hc
    rw [← hc', add_mul]
    linarith

private def moChoices (S : Finset ℕ) (a t : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (S.filter fun p => ¬ p ∣ a).sigma fun p =>
    (moP (t / p)).filter fun r => ¬ r ∣ a ∧ r ≠ p

private lemma mo_memP {p n : ℕ} : p ∈ moP n ↔ Nat.Prime p ∧ p ≤ n := by
  simp [moP, and_comm]

private lemma mo_expand (B K : ℕ) :
    ∃ (S : Finset ℕ) (T : ℕ), (∀ p ∈ S, Nat.Prime p) ∧
      ∀ a t : ℕ, a ≠ 0 → moD a ≤ B → T ≤ t →
        K * (moP t).card ≤ (moChoices S a t).card := by
  classical
  obtain ⟨c, C, hc, hC, N, hN⟩ := mo_analytic
  let L : ℝ := B + 2 * (B + 1) + K * (4 * C / c)
  have he : ∃ U : Finset Nat.Primes, L < ∑ p ∈ U, 1 / (p.val : ℝ) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨U, hU⟩ := he
  let emb : Nat.Primes ↪ ℕ := ⟨fun p => p.val, by
    intro p q h
    exact Subtype.ext h⟩
  let S := U.map emb
  have hS : L < ∑ p ∈ S, 1 / (p : ℝ) := by
    unfold S
    rw [Finset.sum_map]
    exact hU
  have hpS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  have hweight : ∀ p ∈ S, 1 / (p : ℝ) ≤ 1 := by
    intro p hp
    exact div_le_one_of_le₀ (by exact_mod_cast (hpS p hp).one_lt.le)
      (by positivity)
  have hSc : 2 * (B + 1) ≤ S.card := by
    have hh := Finset.sum_le_sum hweight
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    have hz : (0 : ℝ) ≤ K * (4 * C / c) := by positivity
    have hb : (0 : ℝ) ≤ B := by positivity
    dsimp [L] at hS
    exact_mod_cast (show (2 : ℝ) * (B + 1) ≤ S.card by linarith)
  let Q := max 1 (S.sup id)
  let A := max 2 (max N Q)
  refine ⟨S, 2 * A * Q, hpS, ?_⟩
  intro a t ha0 ha ht
  let G := S.filter fun p => ¬ p ∣ a
  let J := S.filter fun p => p ∣ a
  have hJ : J.card ≤ B := by
    apply le_trans (Finset.card_le_card ?_) ha
    intro p hp
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2, ha0⟩
  have hg : (K : ℝ) * (4 * C / c) ≤ ∑ p ∈ G, 1 / (p : ℝ) := by
    have hj := Finset.sum_le_sum (s := J) (fun p hp => hweight p (Finset.mem_filter.mp hp).1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hj
    have hJ' : (J.card : ℝ) ≤ B := by exact_mod_cast hJ
    have hadd : (∑ p ∈ G, 1 / (p : ℝ)) + (∑ p ∈ J, 1 / (p : ℝ)) =
        ∑ p ∈ S, 1 / (p : ℝ) := by
      simp only [G, J, Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p ∣ a <;> simp [h]
    dsimp [L] at hS
    have hb : (0 : ℝ) ≤ 2 * (B + 1) := by positivity
    linarith
  have hQ : 1 ≤ Q := le_max_left _ _
  have hA : 2 ≤ A := le_max_left _ _
  have hQA : Q ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hNA : N ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAt : A ≤ t := calc
    A ≤ 2 * A * Q := by nlinarith
    _ ≤ t := ht
  have hpoint : ∀ p ∈ G,
      c / (4 * C) * (moP t).card * (1 / (p : ℝ)) ≤
        (((moP (t / p)).filter fun r => ¬ r ∣ a ∧ r ≠ p).card : ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hpp := hpS p hp'
    have hpQ : p ≤ Q :=
      le_trans (show id p ≤ S.sup id from Finset.le_sup hp') (le_max_right _ _)
    have hAp : A ≤ t / p := by
      apply (Nat.le_div_iff_mul_le hpp.pos).2
      exact le_trans (Nat.mul_le_mul (by omega : A ≤ 2 * A) hpQ) ht
    have hdiv : t ≤ 2 * (t / p) * p := by
      have hmod := Nat.mod_lt t hpp.pos
      have heq := Nat.div_add_mod t p
      have hpos : 1 ≤ t / p := by omega
      nlinarith
    have hsc : S.card ≤ (moP (t / p)).card := by
      apply Finset.card_le_card
      intro z hz
      have hzQ : z ≤ Q :=
        le_trans (show id z ≤ S.sup id from Finset.le_sup hz) (le_max_right _ _)
      exact mo_memP.mpr ⟨hpS z hz, hzQ.trans (hQA.trans hAp)⟩
    let V := moP (t / p)
    let W := V.filter fun r => ¬ r ∣ a ∧ r ≠ p
    have hw : V.card ≤ 2 * W.card := by
      change S.card ≤ V.card at hsc
      have hbad : (V.filter fun r => ¬ (¬ r ∣ a ∧ r ≠ p)).card ≤ B + 1 := by
        refine (Finset.card_le_card (t := insert p a.divisors) ?_).trans ?_
        · intro r hr
          have hr' := (Finset.mem_filter.mp hr).2
          by_cases h : r = p
          · simp [h]
          · apply Finset.mem_insert_of_mem
            exact Nat.mem_divisors.mpr ⟨by tauto, ha0⟩
        · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ha _)
      have hpart : W.card + (V.filter fun r => ¬ (¬ r ∣ a ∧ r ≠ p)).card = V.card :=
        Finset.card_filter_add_card_filter_not _
      omega
    have hl := (hN (t / p) (hNA.trans (by omega))).1
    have hu := (hN t (hNA.trans hAt)).2
    have hw' : (V.card : ℝ) ≤ 2 * W.card := by exact_mod_cast hw
    have hd' : (t : ℝ) ≤ 2 * ((t / p : ℕ) : ℝ) * p := by exact_mod_cast hdiv
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have ht2 : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    have hd0 : (0 : ℝ) < (t / p : ℕ) := by exact_mod_cast (show 0 < t / p by omega)
    have hlog := Real.log_pos ht2
    have hlog' := Real.log_le_log hd0
      (show ((t / p : ℕ) : ℝ) ≤ t by exact_mod_cast Nat.div_le_self t p)
    change c * ((t / p : ℕ) : ℝ) ≤ (V.card : ℝ) * Real.log (↑(t / p : ℕ)) at hl
    have hvl : c * ((t / p : ℕ) : ℝ) ≤ 2 * (W.card : ℝ) * Real.log t :=
      hl.trans ((mul_le_mul_of_nonneg_left hlog' (by positivity)).trans
        (mul_le_mul_of_nonneg_right hw' hlog.le))
    have hh : c * ((moP t).card : ℝ) * Real.log t ≤
         (4 * C * p * W.card) * Real.log t := by
      calc
        _ ≤ c * (C * t) := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu hc.le
        _ ≤ c * (C * (2 * ((t / p : ℕ) : ℝ) * p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hC.le) hc.le
        _ = 2 * C * p * (c * ((t / p : ℕ) : ℝ)) := by ring
        _ ≤ 2 * C * p * (2 * (W.card : ℝ) * Real.log t) :=
          mul_le_mul_of_nonneg_left hvl (by positivity)
        _ = _ := by ring
    have hh' := le_of_mul_le_mul_right hh hlog
    change c / (4 * C) * (moP t).card * (1 / (p : ℝ)) ≤ (W.card : ℝ)
    calc
      _ = (c * (moP t).card) / (4 * C * p) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).2 (by linarith only [hh'])
  rw [moChoices, Finset.card_sigma]
  suffices hh : (K : ℝ) * (moP t).card ≤
      ∑ p ∈ G, (((moP (t / p)).filter fun r => ¬ r ∣ a ∧ r ≠ p).card : ℝ) by
    exact_mod_cast hh
  calc
    _ = (c / (4 * C) * (moP t).card) * (K * (4 * C / c)) := by
      field_simp
    _ ≤ (c / (4 * C) * (moP t).card) * (∑ p ∈ G, 1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hpoint

private lemma mo_pos {n : ℕ} (h : n ≠ 0) : 0 < moD n := by
  exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, h⟩⟩

private lemma mo_dvd {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : moD a ≤ moD b := by
  apply Finset.card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans h, hb⟩

private lemma mo_small {n B T : ℕ} (hn : n ≠ 0) (hB : moD n ≤ B)
    (hT : ∀ p ∈ n.primeFactors, p < T) : n ≤ (T ^ B) ^ T := by
  have heq : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hcard : n.primeFactors.card ≤ T := by
    simpa using Finset.card_le_card (show n.primeFactors ⊆ Finset.range T from
      fun p hp => Finset.mem_range.mpr (hT p hp))
  calc
    n = _ := heq.symm
    _ ≤ ∏ _p ∈ n.primeFactors, T ^ B := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hd := (hpr.pow_dvd_iff_le_factorization hn).2 (le_refl (n.factorization p))
      have he := mo_dvd hd hn
      rw [mo_pow hpr] at he
      exact (Nat.pow_le_pow_left (hT p hp).le _).trans
        (Nat.pow_le_pow_right (by have := hT p hp; omega) (by omega))
    _ = _ := Finset.prod_const _
    _ ≤ _ := by
      by_cases h : T = 0
      · subst T
        have : n.primeFactors.card = 0 := by omega
        simp [this]
      · exact Nat.pow_le_pow_right (by positivity) hcard

private def moRoot (x : ℕ) (u : ℕ × ℕ) : ℕ := u.2.nthRoot (x / u.1)

private def moCore (x m T : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 x).product (Finset.Icc 1 m)).filter fun u =>
    moD u.1 * (u.2 + 1) = m ∧ T ≤ moRoot x u

private lemma mo_cover {x m B T n : ℕ}
    (hn : n ∈ Finset.Icc 1 x) (hm : moD n = m) (hmB : m ≤ B)
    (hlarge : (T ^ B) ^ T < n) :
    ∃ u ∈ moCore x m T, ∃ q ∈ moP (moRoot x u), u.1 * q ^ u.2 = n := by
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hex : ∃ q ∈ n.primeFactors, T ≤ q := by
    by_contra! h
    exact (not_le_of_gt hlarge) (mo_small hn0 (hm ▸ hmB) h)
  obtain ⟨q, hq, hTq⟩ := hex
  have hpr : q.Prime := (Nat.mem_primeFactors.mp hq).1
  let e := n.factorization q
  have he : e ≠ 0 := by
    intro he0
    rcases (Nat.factorization_eq_zero_iff n q).mp he0 with h | h | h
    · exact h hpr
    · exact h (Nat.mem_primeFactors.mp hq).2.1
    · exact hn0 h
  have hd : q ^ e ∣ n := (hpr.pow_dvd_iff_le_factorization hn0).2 le_rfl
  let a := n / q ^ e
  have ha : a * q ^ e = n := Nat.div_mul_cancel hd
  have ha0 : a ≠ 0 := by
    intro h
    exact hn0 (by simpa [h] using ha.symm)
  have hnd : ¬ q ∣ a := by
    intro h
    have hh : q ^ (e + 1) ∣ n := by
      rw [← ha, pow_succ]
      simpa [mul_comm, mul_left_comm, mul_assoc] using (Nat.mul_dvd_mul_left (q ^ e) h)
    have := (hpr.pow_dvd_iff_le_factorization hn0).1 hh
    change e + 1 ≤ e at this
    omega
  have hdc : moD a * (e + 1) = m := by
    rw [← hm, ← ha, mo_mul ((hpr.coprime_iff_not_dvd.mpr hnd).symm.pow_right e), mo_pow hpr]
  have hae : a ≤ x := (Nat.div_le_self _ _).trans hnx
  have hem : e ≤ m := by
    have hdpos := mo_pos ha0
    nlinarith
  have hroot : q ≤ moRoot x (a, e) := by
    apply (Nat.le_nthRoot_iff he).2
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha0)).2 (by simpa [mul_comm] using ha.le.trans hnx)
  refine ⟨(a, e), Finset.mem_filter.mpr ⟨?_, hdc, hTq.trans hroot⟩,
    q, mo_memP.mpr ⟨hpr, hroot⟩, ha⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero ha0, hae⟩,
    Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero he, hem⟩⟩

private lemma mo_unbounded (M : ℕ) : ∃ n : ℕ, M ≤ (moP n).card := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (n + 1)
    have hsub : insert p (moP n) ⊆ moP p := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact mo_memP.mpr ⟨hpr, le_rfl⟩
      · exact mo_memP.mpr ⟨(mo_memP.mp hq).1, by have := (mo_memP.mp hq).2; omega⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (fun h => by have := (mo_memP.mp h).2; omega)] at hc
    exact (show ∃ n : ℕ, M + 1 ≤ (moP n).card from ⟨p, by omega⟩)

private lemma mo_freq_prime (x : ℕ) : (moP x).card ≤ freq x 2 := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hpx⟩ := mo_memP.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpx⟩, ?_⟩
  change moD p = 2
  simpa only [pow_one] using mo_pow hp 1

private lemma mo_prime_not_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : r ≠ p) :
    ¬ p ∣ r := by
  intro hd
  rcases (Nat.dvd_prime hr).mp hd with h | h
  · have := hp.one_lt
    omega
  · exact hne h.symm

private lemma mo_exp {a e p r : ℕ} (ha : a ≠ 0) (hr : r.Prime) (hp : p.Prime)
    (hrp : r ≠ p) (h : ¬ r ∣ a) :
    (a * r ^ e * p).factorization r = e := by
  rw [Nat.factorization_mul (mul_ne_zero ha (pow_ne_zero _ hr.ne_zero)) hp.ne_zero,
    Nat.factorization_mul ha (pow_ne_zero _ hr.ne_zero), Nat.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd h,
    Nat.factorization_eq_zero_of_not_dvd (mo_prime_not_dvd hr hp (Ne.symm hrp)),
    hr.factorization_self]

private lemma mo_count {B K x m T : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hE : ∀ a t : ℕ, a ≠ 0 → moD a ≤ B → T ≤ t →
      K * (moP t).card ≤ (moChoices S a t).card)
    (hm : m ≤ B) :
    ∃ Z : ℕ, freq x m ≤ (T ^ B) ^ T + 1 + Z ∧
      K * Z ≤ (2 * B + 1) ^ 2 * freq x (2 * m) := by
  classical
  let U := moCore x m T
  let V := U.sigma fun u => moP (moRoot x u)
  let W := U.sigma fun u => moChoices S u.1 (moRoot x u)
  let F : (Σ _ : ℕ × ℕ, Σ _ : ℕ, ℕ) → ℕ :=
    fun z => z.1.1 * z.2.2 ^ z.1.2 * z.2.1
  let H := (T ^ B) ^ T + 1
  refine ⟨V.card, ?_, ?_⟩
  · have hcov : ((Finset.Icc 1 x).filter fun n => moD n = m) ⊆
        Finset.range H ∪ V.image (fun z => z.1.1 * z.2 ^ z.1.2) := by
      intro n hn
      obtain ⟨hnx, hnm⟩ := Finset.mem_filter.mp hn
      by_cases hh : n < H
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hh)
      · obtain ⟨u, hu, q, hq, hnq⟩ := mo_cover hnx hnm hm (show (T ^ B) ^ T < n by omega)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨u, q⟩, Finset.mem_sigma.mpr ⟨hu, hq⟩, hnq⟩)
    exact (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_image_le _))
  · have huinfo : ∀ u ∈ U, 0 < u.1 ∧ 0 < u.2 ∧ moD u.1 * (u.2 + 1) = m ∧
        T ≤ moRoot x u := by
      intro u hu
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hu
      obtain ⟨ha, he⟩ := Finset.mem_product.mp h₁
      exact ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp he).1, h₂⟩
    have hexpand : K * V.card ≤ W.card := by
      dsimp [V, W]
      rw [Finset.card_sigma, Finset.card_sigma, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨ha, he, hd, ht⟩ := huinfo u hu
      exact hE _ _ ha.ne' (by nlinarith) ht
    have hwinfo : ∀ z ∈ W, 0 < z.1.1 ∧ 0 < z.1.2 ∧
        moD z.1.1 * (z.1.2 + 1) = m ∧ Nat.Prime z.2.1 ∧ Nat.Prime z.2.2 ∧
        ¬ z.2.1 ∣ z.1.1 ∧ ¬ z.2.2 ∣ z.1.1 ∧ z.2.2 ≠ z.2.1 ∧
        z.2.2 ≤ moRoot x z.1 / z.2.1 := by
      intro z hz
      obtain ⟨hu, hz⟩ := Finset.mem_sigma.mp hz
      obtain ⟨ha, he, hd, _⟩ := huinfo z.1 hu
      obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hpS, hpa⟩ := Finset.mem_filter.mp hp
      obtain ⟨hrP, hra, hrp⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrpr, hrle⟩ := mo_memP.mp hrP
      exact ⟨ha, he, hd, hS _ hpS, hrpr, hpa, hra, hrp, hrle⟩
    let Y := (Finset.Icc 1 x).filter fun n => moD n = 2 * m
    have hmap : ∀ z ∈ W, F z ∈ Y := by
      intro z hz
      obtain ⟨ha, he, hd, hp, hr, hpa, hra, hrp, hrt⟩ := hwinfo z hz
      have hpr : z.2.1.Coprime z.2.2 :=
        hp.coprime_iff_not_dvd.mpr (mo_prime_not_dvd hp hr hrp)
      have hd' : moD (F z) = 2 * m := by
        dsimp [F]
        rw [mo_mul (((hp.coprime_iff_not_dvd.mpr hpa).mul_right
          (hpr.pow_right _)).symm), mo_mul ((hr.coprime_iff_not_dvd.mpr hra).symm.pow_right _),
          mo_pow hr, hd]
        have hh := mo_pow hp 1
        rw [pow_one] at hh
        rw [hh, mul_comm]
      have hpow : z.2.2 ^ z.1.2 * z.2.1 ≤ (z.2.2 * z.2.1) ^ z.1.2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _
          (by simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos (show 1 ≤ z.1.2 by omega)))
      have ht := (Nat.le_div_iff_mul_le hp.pos).1 hrt
      have hle := hpow.trans
        ((Nat.le_nthRoot_iff he.ne').1 ht)
      have hle' := (Nat.le_div_iff_mul_le ha).1 hle
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hd'⟩
      · dsimp [F]
        have hpositive : 0 < z.1.1 * z.2.2 ^ z.1.2 * z.2.1 := by have := hp.pos; have := hr.pos; positivity
        omega
      · simpa [F, mul_assoc, mul_comm, mul_left_comm] using hle'
    apply hexpand.trans
    apply Finset.card_le_mul_card_image_of_maps_to hmap
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      omega
    let J := W.filter fun z => F z = n
    have hf : J.card ≤ (n.divisors.product n.divisors).card := by
      apply Finset.card_le_card_of_injOn (fun z => (z.2.1, z.2.2))
      · intro z hz
        change z ∈ J at hz
        obtain ⟨hw, hzn⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, he, _, _, _, _, _, _, _⟩ := hwinfo z hw
        apply Finset.mem_product.mpr
        constructor
        · exact Nat.mem_divisors.mpr ⟨hzn ▸ dvd_mul_left _ _, hn0⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hn0⟩
          rw [← hzn]
          exact (dvd_pow_self _ he.ne').trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
      · intro z hz w hw hh
        change z ∈ J at hz
        change w ∈ J at hw
        obtain ⟨hzW, hzn⟩ := Finset.mem_filter.mp hz
        obtain ⟨hwW, hwn⟩ := Finset.mem_filter.mp hw
        obtain ⟨hza, _, _, hzp, hzr, _, hzd, hzne, _⟩ := hwinfo z hzW
        obtain ⟨hwa, _, _, hwp, hwr, _, hwd, hwne, _⟩ := hwinfo w hwW
        have hp : z.2.1 = w.2.1 := congrArg Prod.fst hh
        have hr : z.2.2 = w.2.2 := congrArg Prod.snd hh
        have hze := mo_exp (e := z.1.2) hza.ne' hzr hzp hzne hzd
        have hwe := mo_exp (e := w.1.2) hwa.ne' hwr hwp hwne hwd
        rw [show z.1.1 * z.2.2 ^ z.1.2 * z.2.1 = n from hzn] at hze
        rw [show w.1.1 * w.2.2 ^ w.1.2 * w.2.1 = n from hwn] at hwe
        have he : z.1.2 = w.1.2 := by rw [← hze, ← hwe, hr]
        have ha : z.1.1 = w.1.1 := by
          have h := hzn.trans hwn.symm
          change z.1.1 * z.2.2 ^ z.1.2 * z.2.1 = w.1.1 * w.2.2 ^ w.1.2 * w.2.1 at h
          rw [hp, hr, he] at h
          exact Nat.eq_of_mul_eq_mul_right (pow_pos hwr.pos _)
            (Nat.eq_of_mul_eq_mul_right hwp.pos h)
        have hfst : z.1 = w.1 := Prod.ext ha he
        cases z with
        | mk uz vz =>
          cases w with
          | mk uw vw =>
            change uz = uw at hfst
            subst uw
            cases vz
            cases vw
            dsimp at hp hr
            subst_vars
            rfl
    have hncard : n.divisors.card ≤ 2 * B + 1 := by
      have h := (Finset.mem_filter.mp hn).2
      change n.divisors.card = 2 * m at h
      omega
    exact hf.trans (by
      change (n.divisors ×ˢ n.divisors).card ≤ (2 * B + 1) ^ 2
      rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul hncard hncard)

theorem OMA.solution : type_of% @OMA.S_mo_342473.main := by
  intro B
  let C := (2 * B + 1) ^ 2
  obtain ⟨S, T, hS, hE⟩ := mo_expand B (2 * C)
  let H := (T ^ B) ^ T + 1
  obtain ⟨x₀, hx₀⟩ := mo_unbounded (2 * H + 1)
  refine ⟨x₀, ?_⟩
  intro x hx m hm
  by_contra! hB
  have hx' : (moP x₀).card ≤ (moP x).card :=
    Finset.card_le_card (fun p hp => mo_memP.mpr
      ⟨(mo_memP.mp hp).1, (mo_memP.mp hp).2.trans hx⟩)
  have hl := hx₀.trans (hx'.trans ((mo_freq_prime x).trans (hm.2 2)))
  obtain ⟨Z, hz, hz'⟩ := mo_count hS hE hB
  have hC : 0 < C := by dsimp [C]; positivity
  have hh : C * (2 * Z) ≤ C * freq x m := by
    calc
      _ = (2 * C) * Z := by ring
      _ ≤ C * freq x (2 * m) := hz'
      _ ≤ _ := Nat.mul_le_mul_left _ (hm.2 _)
  have hlast := Nat.le_of_mul_le_mul_left hh hC
  change freq x m ≤ H + Z at hz
  omega
