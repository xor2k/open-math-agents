import OMAStatements.S_mo_134498

open Filter MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_134498

/-- The harmonic weight available in a single block can be arbitrarily large. -/
private theorem exists_harmonic_ge (a : ℝ) :
    ∃ n : ℕ, a ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp a)
  refine ⟨n, ?_⟩
  calc
    a = Real.log (Real.exp a) := (Real.log_exp a).symm
    _ ≤ Real.log (↑(n + 1) : ℝ) :=
      Real.log_le_log (Real.exp_pos _) (hn.le.trans (by exact_mod_cast Nat.le_succ n))
    _ ≤ ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        log_add_one_le_harmonic n

private noncomputable def cutoff (k : ℕ) : ℕ :=
  (exists_harmonic_ge ((k + 1 : ℝ) * 2 ^ k)).choose

private theorem cutoff_bound (k : ℕ) :
    (k + 1 : ℝ) * 2 ^ k ≤ ∑ d ∈ Finset.Icc 1 (cutoff k), (d : ℝ)⁻¹ :=
  (exists_harmonic_ge ((k + 1 : ℝ) * 2 ^ k)).choose_spec

/-- The upper endpoint of each block is a common multiple of its denominators. -/
private noncomputable def endpoint : ℕ → ℕ
  | 0 => 1
  | k + 1 => (endpoint k + 1) * (cutoff k).factorial

private theorem endpoint_strictMono : StrictMono endpoint := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  calc
    endpoint k < (endpoint k + 1) * 1 := by simp
    _ ≤ endpoint (k + 1) := Nat.mul_le_mul_left _ (Nat.factorial_pos _)

private theorem endpoint_pos (k : ℕ) : 0 < endpoint k :=
  lt_of_lt_of_le Nat.zero_lt_one (endpoint_strictMono.monotone (Nat.zero_le k))

private def InBlock (k q : ℕ) : Prop :=
  endpoint k < q ∧ q ≤ endpoint (k + 1) ∧ q ∣ endpoint (k + 1)

private theorem block_unique {k l q : ℕ} (hk : InBlock k q) (hl : InBlock l q) : k = l := by
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hk.1) (hl.2.1.trans (endpoint_strictMono.monotone h))
  · by_contra! h
    exact (not_le_of_gt hl.1) (hk.2.1.trans (endpoint_strictMono.monotone h))

private theorem div_mem_block {k d : ℕ} (hd : d ∈ Finset.Icc 1 (cutoff k)) :
    InBlock k (endpoint (k + 1) / d) ∧ d ∣ endpoint (k + 1) := by
  obtain ⟨hdpos, hdle⟩ := Finset.mem_Icc.mp hd
  have hdvd : d ∣ endpoint (k + 1) :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hdpos hdle) _
  refine ⟨⟨?_, Nat.div_le_self _ _, Nat.div_dvd_of_dvd hdvd⟩, hdvd⟩
  exact (Nat.le_div_iff_mul_le hdpos).2
    (Nat.mul_le_mul_left _ (hdle.trans (Nat.self_le_factorial _)))

private noncomputable def radius (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k / (endpoint (k + 1) : ℝ)

private theorem radius_pos (k : ℕ) : 0 < radius k := by
  have h := endpoint_pos (k + 1)
  unfold radius
  positivity

private theorem radius_le_one (k : ℕ) : radius k ≤ 1 := by
  have h : (1 : ℝ) ≤ endpoint (k + 1) := by exact_mod_cast endpoint_pos (k + 1)
  rw [radius, div_le_one (by positivity)]
  exact (pow_le_one₀ (by norm_num) (by norm_num)).trans h

private noncomputable def approximation (q : ℕ) : ℝ := by
  classical
  exact if h : ∃ k, InBlock k q then radius h.choose else 0

private theorem approximation_of_block {k q : ℕ} (h : InBlock k q) :
    approximation q = radius k := by
  have hex : ∃ l, InBlock l q := ⟨k, h⟩
  rw [approximation, dif_pos hex, block_unique hex.choose_spec h]

private theorem approximation_zero {q : ℕ} (h : ¬ ∃ k, InBlock k q) :
    approximation q = 0 := by
  rw [approximation, dif_neg h]

private theorem approximation_nonneg (q : ℕ) : 0 ≤ approximation q := by
  by_cases h : ∃ k, InBlock k q
  · obtain ⟨k, hk⟩ := h
    rw [approximation_of_block hk]
    exact (radius_pos k).le
  · rw [approximation_zero h]

private theorem approximation_le_one (q : ℕ) : approximation q ≤ 1 := by
  by_cases h : ∃ k, InBlock k q
  · obtain ⟨k, hk⟩ := h
    rw [approximation_of_block hk]
    exact radius_le_one k
  · rw [approximation_zero h]
    exact zero_le_one

private theorem approximation_not_antitone :
    ¬ AntitoneOn (fun q : ℕ => (q : ℝ) * approximation q) (Set.Ici 1) := by
  have hzero : approximation 1 = 0 := approximation_zero fun ⟨k, hk⟩ =>
    (not_lt_of_ge (endpoint_pos k)) hk.1
  have hblock : InBlock 0 (endpoint 1) :=
    ⟨endpoint_strictMono Nat.zero_lt_one, le_rfl, dvd_refl _⟩
  have hone : 1 ≤ endpoint 1 := endpoint_pos 1
  intro h
  have hle := h (Set.mem_Ici.mpr (le_rfl : 1 ≤ (1 : ℕ))) (Set.mem_Ici.mpr hone) hone
  dsimp only at hle
  rw [hzero, approximation_of_block hblock, mul_zero] at hle
  exact (not_le_of_gt (mul_pos (Nat.cast_pos.mpr (endpoint_pos 1)) (radius_pos 0))) hle

private theorem block_mass (k : ℕ) :
    (k + 1 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 (endpoint (k + 1)), (q : ℝ) * approximation q := by
  classical
  let ds := Finset.Icc 1 (cutoff k)
  let q (d : ℕ) := endpoint (k + 1) / d
  let w (n : ℕ) := (n : ℝ) * approximation n
  have hq (d : ℕ) (hd : d ∈ ds) := div_mem_block hd
  have hinj : Set.InjOn q ds := by
    intro d hd e he hde
    have hd' : q d * d = endpoint (k + 1) := Nat.div_mul_cancel (hq d hd).2
    have he' : q e * e = endpoint (k + 1) := Nat.div_mul_cancel (hq e he).2
    exact Nat.eq_of_mul_eq_mul_left ((endpoint_pos k).trans (hq d hd).1.1) (hd'.trans (hde ▸ he').symm)
  have hmul (d : ℕ) (hd : d ∈ ds) : w (q d) = (2 : ℝ)⁻¹ ^ k * (d : ℝ)⁻¹ := by
    have hD : (endpoint (k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (endpoint_pos (k + 1)).ne'
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hd).1)
    simp only [w, q, Nat.cast_div (hq d hd).2 hd0, approximation_of_block (hq d hd).1, radius]
    field_simp
  calc
    (k + 1 : ℝ) = (2 : ℝ)⁻¹ ^ k * ((k + 1 : ℝ) * 2 ^ k) := by
      rw [inv_pow]
      field_simp
    _ ≤ (2 : ℝ)⁻¹ ^ k * ∑ d ∈ ds, (d : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (cutoff_bound k) (by positivity)
    _ = ∑ d ∈ ds, w (q d) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d hd => (hmul d hd).symm
    _ = ∑ n ∈ ds.image q, w n := (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 (endpoint (k + 1)), w n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_Icc.mpr ⟨(endpoint_pos k).trans (hq d hd).1.1, (hq d hd).1.2.1⟩
      · intro n _ _
        exact mul_nonneg (Nat.cast_nonneg _) (approximation_nonneg n)

private theorem approximation_diverges :
    Tendsto (fun n : ℕ => ∑ q ∈ Finset.Icc 1 n, (q : ℝ) * approximation q) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone ?_ ?_
  · intro a b hab
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2.trans hab⟩
    · intro q _ _
      exact mul_nonneg (Nat.cast_nonneg _) (approximation_nonneg q)
  · intro a
    obtain ⟨k, hk⟩ := exists_nat_ge a
    exact ⟨endpoint (k + 1), hk.trans ((by linarith : (k : ℝ) ≤ k + 1).trans (block_mass k))⟩

/-- Numerators that can occur when the denominator is at most `D` and `|x| ≤ m`. -/
private noncomputable def numerators (m D : ℕ) : Finset ℤ :=
  let b : ℤ := ((m + 1) * D : ℕ)
  Finset.Icc (-b) b

private theorem card_numerators (m D : ℕ) :
    (numerators m D).card = 2 * ((m + 1) * D) + 1 := by
  let b := (m + 1) * D
  change (Finset.Icc (-(b : ℤ)) (b : ℤ)).card = 2 * b + 1
  rw [Int.card_Icc]
  omega

private theorem numerator_mem {x : ℝ} {m q D : ℕ} {p : ℤ} (hx : |x| ≤ m)
    (hq : 0 < q) (hqD : q ≤ D) (h : |x - (p : ℝ) / q| ≤ 1) : p ∈ numerators m D := by
  have hcenter : |(p : ℝ) / q| ≤ (m : ℝ) + 1 := by
    calc
      _ = |x + ((p : ℝ) / q - x)| := by congr 1; ring
      _ ≤ |x| + |(p : ℝ) / q - x| := abs_add_le _ _
      _ ≤ _ := add_le_add hx (by rwa [abs_sub_comm])
  rw [abs_div, show |(q : ℝ)| = (q : ℝ) from abs_of_nonneg (Nat.cast_nonneg q)] at hcenter
  have hp := (div_le_iff₀ (Nat.cast_pos.mpr hq)).mp hcenter
  have hb : |(p : ℝ)| ≤ (((m + 1) * D : ℕ) : ℝ) := by
    push_cast
    exact hp.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqD) (by positivity))
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

private noncomputable def blockEvent (m k : ℕ) : Set ℝ :=
  ⋃ p ∈ numerators m (endpoint (k + 1)),
    Metric.ball ((p : ℝ) / (endpoint (k + 1) : ℝ)) (radius k)

/-- Fractions with denominators in the block all lie on the same rational grid. -/
private theorem mem_blockEvent {x : ℝ} {m k q : ℕ} {p : ℤ} (hx : |x| ≤ m)
    (hq : InBlock k q) (h : |x - (p : ℝ) / q| < radius k) : x ∈ blockEvent m k := by
  have hqpos := (endpoint_pos k).trans hq.1
  have hDpos := endpoint_pos (k + 1)
  obtain ⟨t, ht⟩ := hq.2.2
  let j : ℤ := p * (t : ℤ)
  have heq : (j : ℝ) / (endpoint (k + 1) : ℝ) = (p : ℝ) / q := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    rw [ht, Nat.cast_mul]
    push_cast [j]
    ring
  rw [← heq] at h
  exact Set.mem_biUnion (numerator_mem hx hDpos le_rfl (h.le.trans (radius_le_one k)))
    (by simpa only [Metric.mem_ball, Real.dist_eq] using h)

/-- The finite-union estimate sums interval lengths, as in `Erdos999.erdos_999.variants.easy_direction`. -/
private theorem blockEvent_measure (m k : ℕ) :
    volume (blockEvent m k) ≤ ENNReal.ofReal ((4 * ((m : ℝ) + 1) + 2) * (2 : ℝ)⁻¹ ^ k) := by
  let D := endpoint (k + 1)
  have hDpos : 0 < D := endpoint_pos (k + 1)
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hDpos
  have hr := radius_pos k
  calc
    volume (blockEvent m k) ≤
        ∑ p ∈ numerators m D, volume (Metric.ball ((p : ℝ) / (D : ℝ)) (radius k)) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (↑(2 * ((m + 1) * D) + 1 : ℕ) * (2 * radius k)) := by
      simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul, card_numerators,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hcard : (↑(2 * ((m + 1) * D) + 1 : ℕ) : ℝ) ≤
          (2 * ((m : ℝ) + 1) + 1) * (D : ℝ) := by
        push_cast
        linarith
      calc
        _ ≤ ((2 * ((m : ℝ) + 1) + 1) * (D : ℝ)) * (2 * radius k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by
          change _ * (2 * ((2 : ℝ)⁻¹ ^ k / (D : ℝ))) = _
          have hD0 : (D : ℝ) ≠ 0 := by positivity
          field_simp
          ring

private theorem blockEvent_limsup_null (m : ℕ) :
    volume {x | ∃ᶠ k in atTop, x ∈ blockEvent m k} = 0 := by
  apply measure_setOfPred_frequently_eq_zero
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (blockEvent_measure m))
  have hs : Summable (fun k : ℕ => (4 * ((m : ℝ) + 1) + 2) * (2 : ℝ)⁻¹ ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

private def solutions (x : ℝ) : Set (ℤ × ℕ) :=
  {pq | 0 < pq.2 ∧ |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < approximation pq.2}

private theorem solutions_unbounded {x : ℝ} {m : ℕ} (hx : |x| ≤ m)
    (hinf : (solutions x).Infinite) (B : ℕ) : ∃ pq ∈ solutions x, B < pq.2 := by
  by_contra! h
  apply hinf
  refine ((numerators m B).finite_toSet.prod (Finset.Icc 1 B).finite_toSet).subset ?_
  intro pq hpq
  exact ⟨numerator_mem hx hpq.1 (h pq hpq) (hpq.2.le.trans (approximation_le_one _)),
    Finset.mem_Icc.mpr ⟨hpq.1, h pq hpq⟩⟩

private theorem solutions_frequently {x : ℝ} {m : ℕ} (hx : |x| ≤ m)
    (hinf : (solutions x).Infinite) : ∃ᶠ k in atTop, x ∈ blockEvent m k := by
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨⟨p, q⟩, hpq, hq⟩ := solutions_unbounded hx hinf (endpoint N)
  have hlt : |x - (p : ℝ) / (q : ℝ)| < approximation q := hpq.2
  obtain ⟨k, hk⟩ : ∃ k, InBlock k q := by
    by_contra h
    rw [approximation_zero h] at hlt
    exact (not_lt_of_ge (abs_nonneg _)) hlt
  refine ⟨k, ?_, mem_blockEvent hx hk ((approximation_of_block hk) ▸ hlt)⟩
  by_contra! h
  exact (not_le_of_gt hq) (hk.2.1.trans (endpoint_strictMono.monotone h))

private theorem approximation_null : volume {x | (solutions x).Infinite} = 0 := by
  apply measure_mono_null (t := ⋃ m : ℕ, {x | ∃ᶠ k in atTop, x ∈ blockEvent m k})
  · intro x hx
    obtain ⟨m, hm⟩ := exists_nat_ge |x|
    exact Set.mem_iUnion.mpr ⟨m, solutions_frequently hm hx⟩
  · exact measure_iUnion_null blockEvent_limsup_null

end OMA.S_mo_134498

open OMA.S_mo_134498 in
theorem OMA.solution : type_of% @OMA.S_mo_134498.main :=
  ⟨approximation, approximation_nonneg, approximation_not_antitone,
    approximation_diverges, approximation_null⟩
