import OMAStatements.S_mo_316189

open Filter Set OMA.S_mo_316189
open scoped Topology BigOperators

namespace OMA

private theorem moment_zero (a : ℕ → ℝ) : momentSeries a 0 = a 0 := by
  unfold momentSeries
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- The terms of index at least two are bounded by a constant times the square of the argument. -/
private theorem moment_hasDeriv (a : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M) :
    HasDerivAt (momentSeries a) (a 1) 0 := by
  let c (k : ℕ) : ℝ := 1 / ((k + 2).factorial : ℝ)
  have hc : Summable c := by
    simpa only [c, one_pow] using (summable_nat_add_iff 2).2 (Real.summable_pow_div_factorial 1)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (M * ∑' k, c k) ?_).trans_isLittleO
    (Asymptotics.isLittleO_pow_id (by decide : (1 : ℕ) < 2))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with u hu
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
  let b (k : ℕ) := a k * (u ^ k / (k.factorial : ℝ))
  have hb (k : ℕ) : ‖b k‖ ≤ M * (|u| ^ k / (k.factorial : ℝ)) := by
    have hk : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
    simp only [b, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_right (ha k) (div_nonneg (pow_nonneg (abs_nonneg _) _) hk)
  have hs : Summable b := ((Real.summable_pow_div_factorial |u|).mul_left M).of_norm_bounded hb
  have hseries : momentSeries a u = a 0 + a 1 * u + ∑' k, b (k + 2) := by
    calc
      momentSeries a u = (∑ k ∈ Finset.range 2, b k) + ∑' k, b (k + 2) :=
        (hs.sum_add_tsum_nat_add 2).symm
      _ = _ := by simp [Finset.sum_range_succ, b]
  have htail : momentSeries a u - a 0 - u * a 1 = ∑' k, b (k + 2) := by
    rw [hseries]
    ring
  have hterm (k : ℕ) : ‖b (k + 2)‖ ≤ (M * |u| ^ 2) * c k := by
    refine (hb (k + 2)).trans ?_
    have hp : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu.le
    rw [pow_add]
    calc
      _ = (M * |u| ^ 2) * (|u| ^ k / ((k + 2).factorial : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)) (by positivity)
  simp only [zero_add, moment_zero, smul_eq_mul, htail]
  calc
    _ ≤ (M * |u| ^ 2) * ∑' k, c k := tsum_of_norm_bounded (hc.hasSum.mul_left _) hterm
    _ = _ := by rw [norm_pow, Real.norm_eq_abs]; ring

private theorem poissonized_hasDeriv (rate : ℝ) (a : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ k, |a k| ≤ M) :
    HasDerivAt (poissonized rate a) (rate * (a 1 - a 0)) 0 := by
  have hseries : HasDerivAt (momentSeries a) (a 1) (rate * 0) := by
    simpa only [mul_zero] using moment_hasDeriv a M hM ha
  have hscaled : HasDerivAt (fun t : ℝ => momentSeries a (rate * t)) (a 1 * rate) 0 :=
    hseries.comp 0 (hasDerivAt_const_mul rate)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-rate * t)) (-rate) 0 := by
    simpa using (hasDerivAt_const_mul (x := (0 : ℝ)) (-rate)).exp
  have hderiv : -rate * momentSeries a (rate * 0) + Real.exp (-rate * 0) * (a 1 * rate) =
      rate * (a 1 - a 0) := by
    simp only [mul_zero, moment_zero, Real.exp_zero, one_mul]
    ring
  rw [← hderiv]
  exact hexp.mul hscaled

private theorem iterated_bound {A : Type*} [Fintype A] (P : A → A → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hsum : ∀ x, ∑ y : A, P x y = 1)
    (f : A → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) (k : ℕ) (x : A) :
    |iteratedExpectation P f k x| ≤ M := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
      rw [iteratedExpectation, kernelExpectation]
      calc
        _ ≤ ∑ y : A, |P x y * iteratedExpectation P f k y| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y : A, P x y * M := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hP x y)]
          exact mul_le_mul_of_nonneg_left (ih y) (hP x y)
        _ = M := by rw [← Finset.sum_mul, hsum x, one_mul]

private theorem kernel_hasDeriv {A : Type*} [Fintype A] (P : A → A → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hsum : ∀ x, ∑ y : A, P x y = 1)
    (f : A → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (x : A) (rate : ℝ) :
    HasDerivAt (poissonized rate (fun k => iteratedExpectation P f k x))
      (rate * (kernelExpectation P f x - f x)) 0 :=
  poissonized_hasDeriv rate _ M hM fun k => iterated_bound P hP hsum f M hf k x

private theorem fraction_bounds {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fraction n t ∧ fraction n t < 1 := by
  have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
  exact ⟨sub_nonneg.mpr (Nat.floor_le hnt),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

private theorem clock_at_knot (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (k : ℕ) :
    interpolatedClock n S ((k : ℝ) / n) = S k / n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : (n : ℝ) * ((k : ℝ) / n) = k := by field_simp
  simp [interpolatedClock, fraction, gridIndex, h]

private theorem clock_in_cell {n : ℕ} (hn : 0 < n) {S : ℕ → ℝ} (hS : StrictMono S)
    {t : ℝ} (ht : 0 ≤ t) :
    S (gridIndex n t) / n ≤ interpolatedClock n S t ∧
      interpolatedClock n S t < S (gridIndex n t + 1) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < S (gridIndex n t + 1) / n - S (gridIndex n t) / n :=
    sub_pos.mpr (div_lt_div_of_pos_right (hS (Nat.lt_succ_self _)) hnR)
  obtain ⟨hlo, hhi⟩ := fraction_bounds (n := n) ht
  have hleft := mul_nonneg hlo hd.le
  have hright := mul_pos (sub_pos.mpr hhi) hd
  unfold interpolatedClock
  exact ⟨by nlinarith only [hleft], by nlinarith only [hright]⟩

private theorem clock_nonneg {n : ℕ} (hn : 0 < n) {S : ℕ → ℝ} (hS : StrictMono S)
    (hS0 : S 0 = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ interpolatedClock n S t := by
  have h : 0 ≤ S (gridIndex n t) := hS0 ▸ hS.monotone (Nat.zero_le (gridIndex n t))
  exact (div_nonneg h (Nat.cast_nonneg _)).trans (clock_in_cell hn hS ht).1

private theorem clock_strictMono {n : ℕ} (hn : 0 < n) {S : ℕ → ℝ} (hS : StrictMono S)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    interpolatedClock n S x < interpolatedClock n S y := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul := mul_lt_mul_of_pos_left hxy hnR
  have hgrid : gridIndex n x ≤ gridIndex n y := Nat.floor_mono hmul.le
  rcases hgrid.eq_or_lt with h | h
  · have hf : fraction n x < fraction n y := by
      unfold fraction
      rw [h]
      exact sub_lt_sub_right hmul _
    have hd : 0 < S (gridIndex n y + 1) / n - S (gridIndex n y) / n :=
      sub_pos.mpr (div_lt_div_of_pos_right (hS (Nat.lt_succ_self _)) hnR)
    have hprod := mul_lt_mul_of_pos_right hf hd
    unfold interpolatedClock
    rw [h]
    nlinarith only [hprod]
  · exact (clock_in_cell hn hS hx).2.trans_le
      ((div_le_div_of_nonneg_right (hS.monotone (Nat.succ_le_of_lt h)) hnR.le).trans
        (clock_in_cell hn hS (hx.trans hxy.le)).1)

private theorem clock_homeomorph (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (hS0 : S 0 = 0) (hSinf : Tendsto S atTop atTop) :
    ∃ e : Ici (0 : ℝ) ≃ₜ Ici (0 : ℝ),
      ∀ t : Ici (0 : ℝ), (e t : ℝ) = interpolatedClock n S t := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let C : Ici (0 : ℝ) → Ici (0 : ℝ) := fun t =>
    ⟨interpolatedClock n S t, clock_nonneg hn hS hS0 t.property⟩
  have hmono : StrictMono C := fun x _ h => clock_strictMono hn hS x.property h
  have hsurj : Function.Surjective C := by
    intro y
    have hex : ∃ j, (y : ℝ) < S j / n := by
      obtain ⟨j, hj⟩ := (hSinf.eventually_gt_atTop ((y : ℝ) * n)).exists
      exact ⟨j, (lt_div_iff₀ hnR).mpr hj⟩
    classical
    have hj := Nat.find_spec hex
    cases hjn : Nat.find hex with
    | zero =>
        rw [hjn, hS0, zero_div] at hj
        exact (not_lt_of_ge y.property hj).elim
    | succ k =>
        rw [hjn] at hj
        have hylo : S k / n ≤ (y : ℝ) :=
          le_of_not_gt (Nat.find_min hex (by rw [hjn]; exact Nat.lt_succ_self _))
        let d := S (k + 1) / n - S k / n
        have hd : 0 < d := sub_pos.mpr (div_lt_div_of_pos_right (hS (Nat.lt_succ_self _)) hnR)
        let q := ((y : ℝ) - S k / n) / d
        have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hylo) hd.le
        have hq1 : q < 1 := by
          change ((y : ℝ) - S k / n) / d < 1
          rw [div_lt_iff₀ hd, one_mul]
          exact sub_lt_sub_right hj _
        let t := ((k : ℝ) + q) / n
        have ht : 0 ≤ t := div_nonneg (add_nonneg (Nat.cast_nonneg _) hq0) hnR.le
        have hnt : (n : ℝ) * t = (k : ℝ) + q := by
          dsimp [t]
          field_simp
        have hg : gridIndex n t = k := by
          unfold gridIndex
          rw [hnt]
          exact (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hq0)).2
            ⟨by linarith, by linarith⟩
        have hf : fraction n t = q := by simp [fraction, hnt, hg]
        have hqd : q * d = (y : ℝ) - S k / n := by
          dsimp [q]
          field_simp
        refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
        change interpolatedClock n S t = (y : ℝ)
        rw [interpolatedClock, hf, hg]
        dsimp [d] at hqd
        nlinarith only [hqd]
  exact ⟨(hmono.orderIsoOfSurjective C hsurj).toHomeomorph, fun _ => rfl⟩

private theorem clock_path {A : Type*} (n : ℕ) (hn : 0 < n) (S : ℕ → ℝ) (hS : StrictMono S)
    (path : ℕ → A) (count : ℝ → ℕ)
    (hcount : ∀ u k, S k / n ≤ u → u < S (k + 1) / n → count u = k)
    (t : ℝ) (ht : 0 ≤ t) :
    path (count (interpolatedClock n S t)) = path (gridIndex n t) := by
  obtain ⟨hlo, hhi⟩ := clock_in_cell hn hS ht
  rw [hcount _ _ hlo hhi]

/-- The finitely many early arrival times contribute a fixed error before rescaling. -/
private theorem clock_uniform (S : ℕ → ℝ)
    (hlim : Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1))
    (T : ℝ) (hT : 0 ≤ T) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      |interpolatedClock n S t - t| ≤ ε := by
  let δ := ε / (T + 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim δ hδ)
  let C := ∑ k ∈ Finset.range (K + 1), |S k - (k : ℝ)|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (k : ℕ) : |S k - (k : ℝ)| ≤ C + δ * k := by
    by_cases hk : k ≤ K
    · have hkC : |S k - (k : ℝ)| ≤ C :=
        Finset.single_le_sum (fun j _ => abs_nonneg (S j - (j : ℝ)))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      exact hkC.trans (le_add_of_nonneg_right (by positivity))
    · have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hb := hK k (by omega)
      have hratio : S k / (k : ℝ) - 1 = (S k - k) / k := by field_simp
      rw [Real.dist_eq, hratio, abs_div, abs_of_pos hkR, div_lt_iff₀ hkR] at hb
      exact hb.le.trans (le_add_of_nonneg_left hC)
  obtain ⟨N, hN⟩ := exists_nat_ge (C / δ)
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  intro n hn t ht
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hCn : C ≤ δ * n := by
    simpa [mul_comm] using (div_le_iff₀ hδ).1 (hN.trans hNn)
  have hend (j : ℕ) (hj : (j : ℝ) ≤ (n : ℝ) * (T + 1)) :
      |S j / n - (j : ℝ) / n| ≤ ε := by
    rw [← sub_div, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
    calc
      |S j - (j : ℝ)| ≤ C + δ * j := hbound j
      _ ≤ δ * n + δ * ((n : ℝ) * (T + 1)) :=
        add_le_add hCn (mul_le_mul_of_nonneg_left hj hδ.le)
      _ = (δ * (T + 2)) * n := by ring
      _ = ε * n := by rw [div_mul_cancel₀ ε (show T + 2 ≠ 0 by positivity)]
  let k := gridIndex n t
  let q := fraction n t
  have hq : 0 ≤ q ∧ q < 1 := fraction_bounds ht.1
  have hkt : (k : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (mul_nonneg hnR.le ht.1)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (T + 1) := by
    push_cast
    nlinarith only [hkt, mul_le_mul_of_nonneg_left ht.2 hnR.le, hn1]
  have hk : (k : ℝ) ≤ (n : ℝ) * (T + 1) :=
    (Nat.cast_le.mpr (Nat.le_succ k)).trans hk1
  have hdiff : interpolatedClock n S t - t =
      (1 - q) * (S k / n - (k : ℝ) / n) +
        q * (S (k + 1) / n - ((k + 1 : ℕ) : ℝ) / n) := by
    change (1 - q) * (S k / n) + q * (S (k + 1) / n) - t = _
    rw [show q = (n : ℝ) * t - k from rfl]
    push_cast
    field_simp
    ring
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
  rw [hdiff]
  calc
    _ ≤ |(1 - q) * (S k / n - (k : ℝ) / n)| +
        |q * (S (k + 1) / n - ((k + 1 : ℕ) : ℝ) / n)| := abs_add_le ..
    _ ≤ (1 - q) * ε + q * ε := by
      simp only [abs_mul, abs_of_nonneg hq', abs_of_nonneg hq.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (hend k hk) hq')
        (mul_le_mul_of_nonneg_left (hend (k + 1) hk1) hq.1)
    _ = ε := by ring

private theorem clock_comp {A : Type*} [PseudoMetricSpace A] (S : ℕ → ℝ)
    (hS : StrictMono S) (hS0 : S 0 = 0)
    (hlim : Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1))
    (Y : ℕ → ℝ → A) (X : ℝ → A) (T : ℝ) (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc (0 : ℝ) (T + 1)))
    (hY : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) (T + 1),
      dist (Y n t) (X t) ≤ ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
      dist (Y n (interpolatedClock n S t)) (X t) ≤ ε := by
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hX) (ε / 2) hhalf
  obtain ⟨N₁, hN₁, hclock⟩ := clock_uniform S hlim T hT (min 1 δ) (lt_min zero_lt_one hδ)
  obtain ⟨N₂, happrox⟩ := hY (ε / 2) hhalf
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn t ht
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
  let u := interpolatedClock n S t
  have hu : |u - t| ≤ min 1 δ := hclock n hn₁ t ht
  have ht' : t ∈ Icc (0 : ℝ) (T + 1) := ⟨ht.1, by linarith [ht.2]⟩
  have hu' : u ∈ Icc (0 : ℝ) (T + 1) := by
    refine ⟨clock_nonneg (hN₁.trans_le hn₁) hS hS0 ht.1, ?_⟩
    have hle : u - t ≤ 1 := (le_abs_self _).trans (hu.trans (min_le_left _ _))
    linarith [ht.2]
  have hdist : dist u t ≤ δ := by rw [Real.dist_eq]; exact hu.trans (min_le_right _ _)
  change dist (Y n u) (X t) ≤ ε
  calc
    _ ≤ dist (Y n u) (X u) + dist (X u) (X t) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (happrox n hn₂ u hu') (hU u hu' t ht' hdist)
    _ = ε := by ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_316189.main := by
  exact ⟨OMA.poissonized_hasDeriv, (fun _ _ => OMA.kernel_hasDeriv), OMA.clock_at_knot,
    OMA.clock_homeomorph, (fun _ => OMA.clock_path), OMA.clock_uniform, (fun _ _ => OMA.clock_comp)⟩
