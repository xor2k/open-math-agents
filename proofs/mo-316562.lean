import OMAStatements.S_mo_316562

open Filter Set Topology

noncomputable local instance : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace

namespace OMA.SegmentMetric

private def scale (n : ℕ) : ℝ := 16 ^ n

private lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

/-- On each grid cell, the first and third quarters fold onto the right and left endpoints. -/
private noncomputable def fold (n : ℕ) (x : ℝ) : ℝ :=
  x + (3 / 4) / scale n * Real.sin (2 * Real.pi * (scale n * x))

private lemma fold_continuous (n : ℕ) : Continuous (fold n) := by
  unfold fold
  fun_prop

private lemma fold_grid (n j : ℕ) : fold n (j / scale n) = j / scale n := by
  have hp := (scale_pos n).ne'
  have hs : Real.sin (2 * Real.pi * (j : ℝ)) = 0 := by
    simpa [mul_comm] using Real.sin_add_nat_mul_two_pi 0 j
  rw [fold, mul_div_cancel₀ _ hp, hs, mul_zero, add_zero]

private lemma fold_quarter (n j : ℕ) :
    fold n ((j + (1 / 4 : ℝ)) / scale n) = (j + (1 : ℝ)) / scale n := by
  have hp := (scale_pos n).ne'
  have hs : Real.sin (Real.pi / 2 + j * (2 * Real.pi)) = 1 := by
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  unfold fold
  rw [mul_div_cancel₀ _ hp, show 2 * Real.pi * (j + (1 / 4 : ℝ)) =
    Real.pi / 2 + j * (2 * Real.pi) by ring, hs]
  ring

private lemma fold_three_quarters (n j : ℕ) :
    fold n ((j + (3 / 4 : ℝ)) / scale n) = j / scale n := by
  have hp := (scale_pos n).ne'
  have hs : Real.sin ((Real.pi / 2 + Real.pi) + j * (2 * Real.pi)) = -1 := by
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  unfold fold
  rw [mul_div_cancel₀ _ hp, show 2 * Real.pi * (j + (3 / 4 : ℝ)) =
    (Real.pi / 2 + Real.pi) + j * (2 * Real.pi) by ring, hs]
  ring

private lemma fold_zero (n : ℕ) : fold n 0 = 0 := by simp [fold]

private lemma fold_one (n : ℕ) : fold n 1 = 1 := by
  have h := fold_grid n (16 ^ n)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  change fold n (scale n / scale n) = scale n / scale n at h
  simpa [(scale_pos n).ne'] using h

private lemma fold_displacement (n : ℕ) (x : ℝ) :
    dist x (fold n x) ≤ 1 / scale n := by
  have hp := scale_pos n
  have ha : 0 ≤ (3 / 4 : ℝ) / scale n := div_nonneg (by norm_num) hp.le
  rw [dist_comm, Real.dist_eq, fold, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
  calc
    _ ≤ ((3 / 4 : ℝ) / scale n) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) ha
    _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right (by norm_num) hp.le

private lemma fold_dist (n : ℕ) (x y : ℝ) :
    dist (fold n x) (fold n y) ≤ 8 * dist x y := by
  let a := (3 / 4 : ℝ) / scale n
  let b := 2 * Real.pi * scale n
  have hp := scale_pos n
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hab : 1 + a * b ≤ 8 := by
    dsimp [a, b]
    have h : ((3 / 4 : ℝ) / scale n) * (2 * Real.pi * scale n) =
        (3 / 2) * Real.pi := by field_simp [(scale_pos n).ne']; ring
    rw [h]
    linarith [Real.pi_lt_four]
  have hx (t : ℝ) : fold n t = t + a * Real.sin (b * t) := by
    rw [fold, show 2 * Real.pi * (scale n * t) = b * t by dsimp [b]; ring]
  rw [hx, hx, Real.dist_eq, Real.dist_eq]
  calc
    _ = |(x - y) + a * (Real.sin (b * x) - Real.sin (b * y))| := by
      congr 1
      ring
    _ ≤ |x - y| + |a * (Real.sin (b * x) - Real.sin (b * y))| := abs_add_le _ _
    _ ≤ |x - y| + a * |b * x - b * y| := by
      rw [abs_mul, abs_of_nonneg ha]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) ha)
    _ = (1 + a * b) * |x - y| := by rw [← mul_sub, abs_mul, abs_of_nonneg hb]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)

/-- Finite compositions with the coarsest fold on the outside. -/
private noncomputable def chain (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => id
  | m + 1 => chain k m ∘ fold (k + m)

private lemma chain_continuous (k m : ℕ) : Continuous (chain k m) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih => exact ih.comp (fold_continuous _)

private lemma chain_dist (k m : ℕ) (x y : ℝ) :
    dist (chain k m x) (chain k m y) ≤ 8 ^ m * dist x y := by
  induction m generalizing x y with
  | zero => simp [chain]
  | succ m ih =>
    change dist (chain k m (fold (k + m) x)) (chain k m (fold (k + m) y)) ≤ _
    calc
      _ ≤ 8 ^ m * dist (fold (k + m) x) (fold (k + m) y) := ih _ _
      _ ≤ 8 ^ m * (8 * dist x y) :=
        mul_le_mul_of_nonneg_left (fold_dist _ _ _) (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]

private lemma chain_step (k m : ℕ) (x : ℝ) :
    dist (chain k m x) (chain k (m + 1) x) ≤ (2 / scale k) / 2 / 2 ^ m := by
  change dist (chain k m x) (chain k m (fold (k + m) x)) ≤ _
  calc
    _ ≤ 8 ^ m * dist x (fold (k + m) x) := chain_dist _ _ _ _
    _ ≤ 8 ^ m * (1 / scale (k + m)) :=
      mul_le_mul_of_nonneg_left (fold_displacement _ _) (by positivity)
    _ = _ := by
      have h : scale (k + m) = scale k * (8 ^ m * 2 ^ m) := by
        unfold scale
        rw [pow_add, ← mul_pow]
        norm_num
      rw [h]
      field_simp

private lemma chain_shift (k m : ℕ) (x : ℝ) :
    chain k (m + 1) x = fold k (chain (k + 1) m x) := by
  induction m generalizing x with
  | zero => simp [chain]
  | succ m ih =>
    change chain k (m + 1) (fold (k + (m + 1)) x) =
      fold k (chain (k + 1) m (fold (k + 1 + m) x))
    rw [show k + 1 + m = k + (m + 1) by omega]
    exact ih _

private lemma chain_zero (k m : ℕ) : chain k m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [chain, fold_zero] using ih

private lemma chain_one (k m : ℕ) : chain k m 1 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [chain, fold_one] using ih

private noncomputable def coordinate (k : ℕ) (x : ℝ) : ℝ :=
  atTop.limUnder (fun m => chain k m x)

private lemma chain_tendsto (k : ℕ) (x : ℝ) :
    Tendsto (fun m => chain k m x) atTop (𝓝 (coordinate k x)) :=
  (cauchySeq_of_le_geometric_two (chain_step k · x)).tendsto_limUnder

private lemma coordinate_bound (k m : ℕ) (x : ℝ) :
    dist (chain k m x) (coordinate k x) ≤ (2 / scale k) / 2 ^ m :=
  dist_le_of_le_geometric_two_of_tendsto (chain_step k · x) (chain_tendsto k x) m

private lemma coordinate_continuous (k : ℕ) : Continuous (coordinate k) := by
  have h : Tendsto (fun m : ℕ => (2 / scale k) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (2 / scale k)
  have hu : TendstoUniformly (chain k) (coordinate k) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have he := (tendsto_order.mp h).2 ε hε
    filter_upwards [he] with m hm x
    rw [dist_comm]
    exact (coordinate_bound k m x).trans_lt hm
  exact hu.continuous (Eventually.of_forall (chain_continuous k)).frequently

private lemma coordinate_fold (k : ℕ) (x : ℝ) :
    coordinate k x = fold k (coordinate (k + 1) x) := by
  have h : Tendsto (fun m => chain k (m + 1) x) atTop (𝓝 (coordinate k x)) :=
    (tendsto_add_atTop_iff_nat 1).2 (chain_tendsto k x)
  refine tendsto_nhds_unique h ?_
  exact ((fold_continuous k).continuousAt.tendsto.comp (chain_tendsto (k + 1) x)).congr
    fun m => (chain_shift k m x).symm

private lemma coordinate_zero (k : ℕ) : coordinate k 0 = 0 := by
  exact tendsto_nhds_unique (chain_tendsto k 0) (by simp [chain_zero])

private lemma coordinate_one (k : ℕ) : coordinate k 1 = 1 := by
  exact tendsto_nhds_unique (chain_tendsto k 1) (by simp [chain_one])

private lemma coordinate_tendsto (x : ℝ) :
    Tendsto (fun k : ℕ => coordinate k x) atTop (𝓝 x) := by
  have h : Tendsto (fun k : ℕ => 2 / scale k) atTop (𝓝 0) := by
    simpa only [scale, div_eq_mul_inv, ← inv_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 16⁻¹)
        (by norm_num : (16 : ℝ)⁻¹ < 1)).const_mul 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(tendsto_order.mp h).2 ε hε] with k hk
  rw [dist_comm]
  exact ((by simpa [chain] using coordinate_bound k 0 x) :
    dist x (coordinate k x) ≤ 2 / scale k).trans_lt hk

private lemma coordinate_eq_of_le {x y : ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hxy : coordinate n x = coordinate n y) : coordinate k x = coordinate k y := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    rwa [this]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hkn
    · exact hxy
    · apply ih (Nat.le_of_lt_succ hkn)
      rw [coordinate_fold n x, coordinate_fold n y, hxy]

/-- Repeating each coordinate five times makes the metric tail decay faster than the grid size. -/
private noncomputable def embedding (x : unitInterval) (i : ℕ) : ℝ :=
  coordinate (i / 5) x

private lemma embedding_continuous : Continuous embedding :=
  continuous_pi fun i => (coordinate_continuous (i / 5)).comp continuous_subtype_val

private lemma embedding_injective : Function.Injective embedding := by
  intro x y h
  apply Subtype.ext
  refine tendsto_nhds_unique (coordinate_tendsto (x : ℝ)) ?_
  refine (coordinate_tendsto (y : ℝ)).congr fun k => ?_
  have hdiv : 5 * k / 5 = k := by omega
  simpa only [embedding, hdiv] using (congrFun h (5 * k)).symm

private noncomputable def counterDist (x y : unitInterval) : ℝ :=
  dist (embedding x) (embedding y)

private lemma counterDist_forward (x : unitInterval) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : unitInterval, |(x : ℝ) - y| < δ → counterDist x y < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    (embedding_continuous.continuousAt (x := x)) ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hh : dist x y < δ := hy
  rw [counterDist, dist_comm]
  exact h (by rwa [dist_comm])

private lemma counterDist_backward (x : unitInterval) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : unitInterval, counterDist x y < δ → |(x : ℝ) - y| < ε := by
  have he := (embedding_continuous.isClosedEmbedding embedding_injective).isEmbedding
  have hn := Metric.ball_mem_nhds x hε
  rw [he.isInducing.nhds_eq_comap] at hn
  obtain ⟨s, hs, hsub⟩ := Filter.mem_comap.mp hn
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hym : embedding y ∈ Metric.ball (embedding x) δ := by
    simpa [Metric.mem_ball, counterDist, dist_comm] using hy
  have hball : y ∈ Metric.ball x ε := hsub (hδs hym)
  change dist x y < ε
  simpa only [Metric.mem_ball, dist_comm] using hball

private noncomputable def tailBound (n : ℕ) : ℝ := 2 * (2⁻¹ : ℝ) ^ (5 * (n + 1))

/-- Points in one fiber of the nth coordinate have only the metric tail between them. -/
private lemma counterDist_of_coordinate_eq {x y : unitInterval} {n : ℕ}
    (h : coordinate n x = coordinate n y) : counterDist x y ≤ tailBound n := by
  let N := 5 * (n + 1)
  let a (i : ℕ) := min ((2⁻¹ : ℝ) ^ i) (dist (embedding x i) (embedding y i))
  have ha : Summable a := by
    simpa only [Encodable.encode_nat] using PiCountable.dist_summable (embedding x) (embedding y)
  have he : counterDist x y = ∑' i, a i := by
    simp only [counterDist, PiCountable.dist_eq_tsum, Encodable.encode_nat, a]
  have haz : ∑ i ∈ Finset.range N, a i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiN := Finset.mem_range.mp hi
    have hik : i / 5 ≤ n := by dsimp [N] at hiN; omega
    have hxy : embedding x i = embedding y i := coordinate_eq_of_le hik h
    simp [a, hxy]
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  calc
    counterDist x y = ∑' i, a (i + N) := by
      rw [he, ← ha.sum_add_tsum_nat_add N, haz, zero_add]
    _ ≤ ∑' i : ℕ, (2⁻¹ : ℝ) ^ N * (2⁻¹ : ℝ) ^ i := by
      refine Summable.tsum_le_tsum (fun i => ?_) (ha.comp_injective (by
        intro i j hij
        exact Nat.add_right_cancel hij)) (hg.mul_left _)
      simpa only [a, pow_add, mul_comm] using
        (min_le_left ((2⁻¹ : ℝ) ^ (i + N)) (dist (embedding x (i + N)) (embedding y (i + N))))
    _ = tailBound n := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num [tailBound, N, mul_comm]

/-- First hitting times lift levels in increasing order, with the last level lifted at the endpoint. -/
private lemma ordered_lift {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∃ q : ℝ → unitInterval, MonotoneOn q unitInterval ∧
      (∀ t ∈ unitInterval, f (q t) = t) ∧ q 0 = 0 ∧ q 1 = 1 := by
  let s (t : ℝ) : Set ℝ := unitInterval ∩ f ⁻¹' {t}
  have hs (t : ℝ) : IsCompact (s t) := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hmem {t : ℝ} (ht : t ∈ unitInterval) : sInf (s t) ∈ s t := by
    have ht' : t ∈ Icc (f 0) (f 1) := by simpa [h0, h1] using ht
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn ht'
    exact (hs t).sInf_mem ⟨z, hz, he⟩
  let q (t : ℝ) : unitInterval := if t = 1 then 1 else projIcc 0 1 zero_le_one (sInf (s t))
  have hq {t : ℝ} (ht : t ∈ unitInterval) (hne : t ≠ 1) :
      (q t : ℝ) = sInf (s t) := by
    simp only [q, if_neg hne, projIcc_of_mem zero_le_one (hmem ht).1]
  have hright (t : ℝ) (ht : t ∈ unitInterval) : f (q t) = t := by
    by_cases h : t = 1
    · subst t
      simpa [q] using h1
    · rw [hq ht h]
      exact (hmem ht).2
  refine ⟨q, ?_, hright, ?_, by simp [q]⟩
  · intro u hu v hv huv
    by_cases hv1 : v = 1
    · subst v
      rw [show q 1 = 1 by simp [q]]
      exact unitInterval.le_one'
    · have hu1 : u ≠ 1 := fun h => hv1 (le_antisymm hv.2 (h ▸ huv))
      have hu' : u ∈ Icc (f 0) (f (q v)) := by
        rw [h0, hright v hv]
        exact ⟨hu.1, huv⟩
      obtain ⟨z, hz, hzu⟩ :=
        intermediate_value_Icc (unitInterval.nonneg (q v)) hf.continuousOn hu'
      change (q u : ℝ) ≤ (q v : ℝ)
      rw [hq hu hu1]
      exact (csInf_le (hs u).bddBelow ⟨⟨hz.1, hz.2.trans (unitInterval.le_one _)⟩, hzu⟩).trans hz.2
  · apply Subtype.ext
    rw [hq unitInterval.zero_mem zero_ne_one]
    exact le_antisymm (csInf_le (hs 0).bddBelow ⟨unitInterval.zero_mem, h0⟩)
      (hmem unitInterval.zero_mem).1.1

/-- An increasing function has its total increment bounded by the cost of each folded cover. -/
private lemma no_increasing_lipschitz (G : unitInterval → ℝ) (hG : StrictMono G)
    (C : ℝ) (hC : 0 < C) (hLip : ∀ x y, |G x - G y| ≤ C * counterDist x y) : False := by
  have bound (n : ℕ) : G 1 - G 0 ≤ scale n * (2 * C * tailBound n) := by
    obtain ⟨q, hmono, hright, hq0, hq1⟩ :=
      ordered_lift (coordinate_continuous (n + 1)) (coordinate_zero (n + 1))
        (coordinate_one (n + 1))
    let N : ℕ := 16 ^ n
    have hN : (N : ℝ) = scale n := by simp [N, scale]
    have hp := scale_pos n
    let t (j : ℝ) := j / scale n
    have hmem {j : ℝ} (hj0 : 0 ≤ j) (hjN : j ≤ scale n) : t j ∈ unitInterval :=
      ⟨div_nonneg hj0 hp.le, (div_le_iff₀ hp).mpr (by rwa [one_mul])⟩
    have hdiff {u v : unitInterval} (he : coordinate n u = coordinate n v) :
        G v - G u ≤ C * tailBound n :=
      (le_abs_self _).trans ((hLip v u).trans
        (mul_le_mul_of_nonneg_left (counterDist_of_coordinate_eq he.symm) hC.le))
    have hcell (j : ℕ) (hj : j + 1 ≤ N) :
        G (q (t (j + 1))) - G (q (t j)) ≤ 2 * C * tailBound n := by
      have hjR : (j : ℝ) + 1 ≤ scale n := by rw [← hN]; exact_mod_cast hj
      have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      let a := t j
      let b := t (j + (1 / 4))
      let c := t (j + (3 / 4))
      let d := t (j + 1)
      have ha : a ∈ unitInterval := hmem hj0 (by linarith)
      have hb : b ∈ unitInterval := hmem (by linarith) (by linarith)
      have hc : c ∈ unitInterval := hmem (by linarith) (by linarith)
      have hd : d ∈ unitInterval := hmem (by linarith) hjR
      have heac : coordinate n (q a) = coordinate n (q c) := by
        rw [coordinate_fold n, coordinate_fold n, hright a ha, hright c hc]
        exact (fold_grid n j).trans (fold_three_quarters n j).symm
      have hebd : coordinate n (q b) = coordinate n (q d) := by
        rw [coordinate_fold n, coordinate_fold n, hright b hb, hright d hd]
        have hd' : fold n d = d := by
          simpa only [d, t, Nat.cast_add, Nat.cast_one] using fold_grid n (j + 1)
        exact (fold_quarter n j).trans hd'.symm
      have hbc : b ≤ c := div_le_div_of_nonneg_right (by linarith) hp.le
      have hGbc := hG.monotone (hmono hb hc hbc)
      change G (q d) - G (q a) ≤ _
      linarith [hdiff heac, hdiff hebd]
    have hsteps (j : ℕ) (hj : j ≤ N) :
        G (q (t j)) - G 0 ≤ j * (2 * C * tailBound n) := by
      induction j with
      | zero => simp [t, hq0]
      | succ j ih =>
        have hprev := ih (by omega)
        have hnext := hcell j hj
        push_cast
        linarith
    have htN : t (N : ℝ) = 1 := by
      change (N : ℝ) / scale n = 1
      rw [hN, div_self hp.ne']
    have h := hsteps N le_rfl
    rwa [htN, hq1, hN] at h
  have bound_eq (n : ℕ) : scale n * (2 * C * tailBound n) = (C / 8) * (2⁻¹ : ℝ) ^ n := by
    unfold scale tailBound
    rw [Nat.mul_add, mul_one, pow_add, pow_mul]
    have h : (16 : ℝ) * (2⁻¹ : ℝ) ^ 5 = 2⁻¹ := by norm_num
    conv_rhs => rw [← h, mul_pow]
    ring
  have hlim : Tendsto (fun n : ℕ => (C / 8) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (C / 8)
  have hpos : 0 < G 1 - G 0 := sub_pos.mpr (hG (by change (0 : ℝ) < 1; norm_num))
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 _ hpos).exists
  exact hn.not_ge ((bound n).trans_eq (bound_eq n))

end OMA.SegmentMetric

open OMA.SegmentMetric in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316562.main) := by
  intro H
  have hsep (x y : unitInterval) : counterDist x y = 0 ↔ x = y := by
    exact dist_eq_zero.trans embedding_injective.eq_iff
  have hsym (x y : unitInterval) : counterDist x y = counterDist y x :=
    dist_comm (embedding x) (embedding y)
  have htri (x y z : unitInterval) :
      counterDist x z ≤ counterDist x y + counterDist y z :=
    dist_triangle (embedding x) (embedding y) (embedding z)
  obtain ⟨h, C, hC, hLip⟩ := H counterDist hsep hsym htri counterDist_forward counterDist_backward
  let G (x : unitInterval) : ℝ := h x
  have hc : Continuous G := continuous_subtype_val.comp h.continuous
  have hi : Function.Injective G := Subtype.val_injective.comp h.injective
  rcases hc.strictMono_of_inj_boundedOrder' hi with hm | ha
  · exact no_increasing_lipschitz G hm C hC hLip
  · refine no_increasing_lipschitz (fun x => -G x) (fun _ _ hxy => neg_lt_neg (ha hxy)) C hC
      (fun x y => ?_)
    rw [neg_sub_neg]
    simpa only [G, hsym y x] using hLip y x
