import OMAStatements.S_oeis_a091529

open Filter Topology Finset
open OMA.S_oeis_a091529 (residue)

namespace OMA

private theorem factorial_eq_prod_Icc (k : ℕ) :
    k.factorial = ∏ i ∈ Icc 1 k, i := by
  rw [← Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
    Nat.add_sub_cancel, Nat.factorial_eq_prod_range_add_one]
  simp only [add_comm]

private theorem multiple_avoiding {a k : ℕ} (ha : 0 < a) (hk : 3 * a ≤ k)
    (j x : ℕ) : ∃ y ∈ Icc 1 k, a ∣ y ∧ y ≠ j ∧ y ≠ x := by
  by_contra! h
  have h₁ := h a (mem_Icc.mpr ⟨by omega, by omega⟩) (dvd_refl a)
  have h₂ := h (2 * a) (mem_Icc.mpr ⟨by omega, by omega⟩) (dvd_mul_left a 2)
  have h₃ := h (3 * a) (mem_Icc.mpr ⟨by omega, hk⟩) (dvd_mul_left a 3)
  omega

-- The factorial with one factor removed still contains distinct multiples of both divisors.
private theorem mul_dvd_factorial_div {a b k j : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hak : 3 * a ≤ k) (hbk : 3 * b ≤ k) (hj : j ∈ Icc 1 k) :
    a * b ∣ k.factorial / j := by
  obtain ⟨x, hx, hax, hxj, _⟩ := multiple_avoiding ha hak j j
  obtain ⟨y, hy, hby, hyj, hyx⟩ := multiple_avoiding hb hbk j x
  have hsub : ({x, y} : Finset ℕ) ⊆ (Icc 1 k).erase j := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_erase.mpr ⟨hxj, hx⟩
    · exact mem_erase.mpr ⟨hyj, hy⟩
  have hd : x * y ∣ ∏ i ∈ (Icc 1 k).erase j, i := by
    simpa [Ne.symm hyx] using prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hsub
  have hjpos : 0 < j := (mem_Icc.mp hj).1
  rw [factorial_eq_prod_Icc, ← prod_erase_mul _ (fun i : ℕ => i) hj,
    Nat.mul_div_cancel _ hjpos]
  exact (mul_dvd_mul hax hby).trans hd

private theorem residue_eq_zero_of_mul {n a b : ℕ}
    (ha : 7 ≤ a) (hb : 7 ≤ b) (hn : n + 1 = a * b) : residue n = 0 := by
  unfold residue
  apply Nat.mod_eq_zero_of_dvd
  rw [hn]
  apply Finset.dvd_sum
  intro k hk
  apply Finset.dvd_sum
  intro j hj
  have hka := (mem_Icc.mp hk).2
  have hna : 6 * a ≤ n := by
    have h := Nat.mul_le_mul_left a hb
    omega
  have hnb : 6 * b ≤ n := by
    have h := Nat.mul_le_mul_right b ha
    omega
  by_cases hhalf : n - k ≤ k
  · exact dvd_mul_of_dvd_left (mul_dvd_factorial_div (by omega) (by omega)
      (by omega) (by omega) hj) _
  · have hone : 1 ∈ Icc 1 (n - k) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h := mul_dvd_factorial_div (a := a) (b := b) (by omega) (by omega)
      (by omega) (by omega) hone
    exact dvd_mul_of_dvd_right (by simpa using h) _

private theorem nonzero_small_or_prime_mul {n : ℕ} (hn : residue n ≠ 0) :
    n < 216 ∨ ∃ c p : ℕ, 1 ≤ c ∧ c ≤ 6 ∧ p.Prime ∧ n + 1 = c * p := by
  classical
  by_cases hs : n < 216
  · exact Or.inl hs
  right
  have hex : ∃ d : ℕ, 7 ≤ d ∧ d ∣ n + 1 :=
    ⟨n + 1, by omega, dvd_refl _⟩
  let d := Nat.find hex
  have hdmin {t : ℕ} (ht : 7 ≤ t) (htn : t ∣ n + 1) : d ≤ t :=
    Nat.find_min' hex ⟨ht, htn⟩
  obtain ⟨hd7, hd⟩ : 7 ≤ d ∧ d ∣ n + 1 := Nat.find_spec hex
  obtain ⟨c, hc⟩ := hd
  have hc6 : c ≤ 6 := by
    by_contra! hc7
    exact hn (residue_eq_zero_of_mul hd7 hc7 hc)
  have hd36 : 36 < d := by
    by_contra! h
    have hmul := Nat.mul_le_mul h hc6
    omega
  have hdprime : d.Prime := by
    by_contra hp
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    have ha6 : a ≤ 6 := by
      by_contra! ha7
      exact (not_le_of_gt ha) (hdmin ha7 (dvd_trans ⟨b, hab.symm⟩ ⟨c, hc⟩))
    have hb6 : b ≤ 6 := by
      by_contra! hb7
      exact (not_le_of_gt hb) (hdmin hb7 (dvd_trans ⟨a, by rw [mul_comm, hab]⟩ ⟨c, hc⟩))
    have hmul := Nat.mul_le_mul ha6 hb6
    omega
  refine ⟨c, d, ?_, hc6, hdprime, hc.trans (mul_comm d c)⟩
  by_contra! h
  have hc0 : c = 0 := by omega
  simp [hc0] at hc

private theorem residue_count_le (N : ℕ) :
    ((Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤ 216 + 6 * (N + 1).primeCounting := by
  let pairs := (Icc 1 6).product (Nat.primesLE (N + 1))
  let f : ℕ × ℕ → ℕ := fun cp => cp.1 * cp.2 - 1
  have hsub : ((Icc 1 N).filter (fun n => residue n ≠ 0)) ⊆
      range 216 ∪ pairs.image f := by
    intro n hn
    obtain ⟨hnIcc, hnres⟩ := mem_filter.mp hn
    obtain hs | ⟨c, p, hc1, hc6, hp, heq⟩ := nonzero_small_or_prime_mul hnres
    · exact mem_union.mpr (Or.inl (mem_range.mpr hs))
    · have hpN : p ≤ N + 1 := calc
        p = 1 * p := (one_mul _).symm
        _ ≤ c * p := Nat.mul_le_mul_right p hc1
        _ = n + 1 := heq.symm
        _ ≤ N + 1 := Nat.succ_le_succ (mem_Icc.mp hnIcc).2
      apply mem_union.mpr
      right
      apply mem_image.mpr
      refine ⟨(c, p), mem_product.mpr ⟨mem_Icc.mpr ⟨hc1, hc6⟩, ?_⟩, ?_⟩
      · exact Nat.mem_primesLE.mpr ⟨hpN, hp⟩
      · have h := congrArg (fun m : ℕ => m - 1) heq.symm
        simpa [f] using h
  calc
    _ ≤ (range 216 ∪ pairs.image f).card := card_le_card hsub
    _ ≤ (range 216).card + (pairs.image f).card := card_union_le _ _
    _ ≤ (range 216).card + pairs.card := Nat.add_le_add_left card_image_le _
    _ = 216 + 6 * (N + 1).primeCounting := by
      simp [pairs, Nat.primesLE_card_eq_primeCounting]

-- adapted from `pc_div_tendsto` in proofs/oeis-a316942.lean
private theorem pc_div_tendsto :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hC := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hC' : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
    have := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hC
    filter_upwards [this] with n hn
    simpa using hn
  have hlim : Tendsto (fun n : ℕ => (Real.log 4 + 1) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n
    positivity
  · filter_upwards [hC', eventually_ge_atTop 2] with n hn h2
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_iff₀ hn0]
    calc
      (n.primeCounting : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := hn
      _ = (Real.log 4 + 1) / Real.log (n : ℝ) * (n : ℝ) := by ring

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun N => by
      change N ≤ 2 * N
      omega) tendsto_id
  have hprimes := pc_div_tendsto.comp hdouble
  have hconst : Tendsto (fun N : ℕ => (216 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun N : ℕ => (216 : ℝ) / (N : ℝ) +
      12 * ((Nat.primeCounting (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, Function.comp_def] using
      hconst.add (hprimes.const_mul (12 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards with N
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hle := (residue_count_le N).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 6
        (Nat.monotone_primeCounting (show N + 1 ≤ 2 * N by omega))) 216)
    have hcast : (((Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
        216 + 6 * (Nat.primeCounting (2 * N) : ℝ) := by
      exact_mod_cast hle
    calc
      _ ≤ (216 + 6 * (Nat.primeCounting (2 * N) : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcast (by positivity)
      _ = _ := by push_cast; ring
