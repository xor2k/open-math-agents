import OMAStatements.S_mo_469748

namespace OMA.Proof_mo_469748

open OMA.S_mo_469748 MeasureTheory Set
open scoped ENNReal

private theorem weight_pos (t : ℝ) : 0 < bandWeight t := by
  unfold bandWeight
  positivity

private theorem weight_complement (t : ℝ) :
    1 - bandWeight t = Real.exp t * bandWeight t := by
  have h : 0 < 1 + Real.exp t := by positivity
  unfold bandWeight
  field_simp [h.ne']
  ring

private theorem weight_strictAnti : StrictAnti bandWeight := by
  intro s t hst
  unfold bandWeight
  exact (inv_lt_inv₀ (by positivity) (by positivity)).2
    (add_lt_add_right (Real.exp_lt_exp.mpr hst) 1)

private theorem weight_continuous : Continuous bandWeight := by
  unfold bandWeight
  exact (continuous_const.add Real.continuous_exp).inv₀
    (fun t => ne_of_gt (by positivity : 0 < 1 + Real.exp t))

private theorem geometric_density (t x : ℝ) (ht : 0 < t) (ht' : t < 1) :
    bandWeight t * (density 0 x ^ (1 - t) * density 1 x ^ t) =
      (bandWeight 0 ^ (1 - t) * bandWeight 1 ^ t) * density t x := by
  classical
  by_cases hl : x ∈ leftBand
  · simp only [density, if_pos hl]
    ring
  by_cases hr : x ∈ rightBand
  · simp only [density, if_neg hl, if_pos hr, weight_complement, Real.exp_zero, one_mul]
    rw [Real.mul_rpow (Real.exp_pos 1).le (weight_pos 1).le, ← Real.exp_mul, one_mul]
    ring
  · simp [density, hl, hr, Real.zero_rpow ht.ne',
      Real.zero_rpow (sub_pos.mpr ht').ne']

private theorem volume_left : volume leftBand = 1 := by
  norm_num [leftBand, Real.volume_Icc]

private theorem volume_right : volume rightBand = 1 := by
  norm_num [rightBand, Real.volume_Icc]

private theorem interpolant_probability (t : ℝ) : IsProbabilityMeasure (interpolant t) := by
  refine ⟨?_⟩
  have h : 0 ≤ 1 - bandWeight t := by
    rw [weight_complement]
    exact mul_nonneg (Real.exp_pos t).le (weight_pos t).le
  simp only [interpolant, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, volume_left, volume_right, mul_one]
  rw [← ENNReal.ofReal_add (weight_pos t).le h, add_sub_cancel, ENNReal.ofReal_one]

private theorem interpolant_supported (t : ℝ) : interpolant t (Icc 0 3)ᶜ = 0 := by
  have hl : leftBand ⊆ Icc (0 : ℝ) 3 := fun _ hx =>
    ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hr : rightBand ⊆ Icc (0 : ℝ) 3 := fun _ hx =>
    ⟨le_trans (by norm_num) hx.1, hx.2⟩
  have hempty {A : Set ℝ} (hA : A ⊆ Icc (0 : ℝ) 3) : (Icc 0 3)ᶜ ∩ A = ∅ := by
    have hd : Disjoint (Icc (0 : ℝ) 3)ᶜ A :=
      disjoint_left.mpr fun _ h₁ h₂ => ((mem_compl_iff _ _).mp h₁) (hA h₂)
    exact hd.inter_eq
  simp [interpolant, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply
    measurableSet_Icc.compl, hempty hl, hempty hr]

private theorem left_cut_mass (t : ℝ) {U : Set ℝ}
    (hl : leftBand ⊆ U) (hr : Disjoint U rightBand) :
    interpolant t U = ENNReal.ofReal (bandWeight t) := by
  have hzero : volume.restrict rightBand U = 0 := by
    rw [Measure.restrict_apply' (s := rightBand) measurableSet_Icc, hr.inter_eq,
      measure_empty]
  simp [interpolant, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_superset hl,
    volume_left, hzero]

private theorem transport_lower (s t : ℝ) :
    ENNReal.ofReal (bandWeight s - bandWeight t) ≤ transportSq (interpolant s) (interpolant t) := by
  apply le_sInf
  rintro _ ⟨π, hfst, hsnd, rfl⟩
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic 1
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iio 2
  have hA : π A = ENNReal.ofReal (bandWeight s) := by
    rw [← Measure.map_apply measurable_fst measurableSet_Iic, hfst]
    apply left_cut_mass s (fun _ hx => hx.2)
    exact disjoint_left.mpr fun x (hx : x ≤ 1) (hy : x ∈ rightBand) =>
      (by norm_num : ¬ (2 : ℝ) ≤ 1) (hy.1.trans hx)
  have hB : π B = ENNReal.ofReal (bandWeight t) := by
    rw [← Measure.map_apply measurable_snd measurableSet_Iio, hsnd]
    apply left_cut_mass t (fun _ hx => hx.2.trans_lt (by norm_num))
    exact disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx
  -- The lost left-band mass must travel from a first coordinate at most 1 to a second at least 2.
  have hmass : ENNReal.ofReal (bandWeight s - bandWeight t) ≤ π (A \ B) := by
    rw [ENNReal.ofReal_sub _ (weight_pos t).le, tsub_le_iff_right, ← hA, ← hB]
    exact (measure_mono (subset_sdiff_union A B)).trans (measure_union_le _ _)
  have hmeas : MeasurableSet (A \ B) :=
    (measurable_fst measurableSet_Iic).diff (measurable_snd measurableSet_Iio)
  calc
    ENNReal.ofReal (bandWeight s - bandWeight t) ≤ π (A \ B) := hmass
    _ = ∫⁻ z in A \ B, (1 : ℝ≥0∞) ∂π := by simp
    _ ≤ ∫⁻ z in A \ B, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := by
      apply setLIntegral_mono' hmeas
      intro z hz
      have h₁ : z.1 ≤ 1 := hz.1
      have h₂ : 2 ≤ z.2 := le_of_not_gt hz.2
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (z.1 - z.2 + 1)]
    _ ≤ ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂π := setLIntegral_le_lintegral _ _

private theorem no_speed_bound :
    ¬ ∃ m : ℝ → ℝ, IntervalIntegrable m volume 0 1 ∧
      ∀ s t, 0 < s → s < t → t < 1 →
        0 ≤ (∫ u in s..t, m u) ∧
        transportSq (interpolant s) (interpolant t) ≤
          ENNReal.ofReal ((∫ u in s..t, m u) ^ 2) := by
  rintro ⟨m, hm, hbound⟩
  have hint {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable m volume s t := by
    apply hm.mono_set
    rw [uIcc_of_le hst, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hs ht
  -- Repeatedly split the interval at the midpoint of the two band weights.
  have hdiv (n : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
      ((n : ℝ) + 1) * (bandWeight s - bandWeight t) ≤ (∫ u in s..t, m u) ^ 2 := by
    induction n generalizing s t with
    | zero =>
      simpa using
        (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (∫ u in s..t, m u))).mp
          ((transport_lower s t).trans (hbound s t hs hst ht).2)
    | succ n ih =>
      have hw := weight_strictAnti hst
      obtain ⟨u, hu, hmid⟩ := intermediate_value_Icc' hst.le weight_continuous.continuousOn
        (show (bandWeight s + bandWeight t) / 2 ∈ Icc (bandWeight t) (bandWeight s)
          from ⟨by linarith, by linarith⟩)
      have hsu : s < u := lt_of_le_of_ne hu.1 fun h => by rw [← h] at hmid; linarith
      have hut : u < t := lt_of_le_of_ne hu.2 fun h => by rw [h] at hmid; linarith
      let a := ∫ x in s..u, m x
      let b := ∫ x in u..t, m x
      have ha : 0 ≤ a := (hbound s u hs hsu (hut.trans ht)).1
      have hb : 0 ≤ b := (hbound u t (hs.trans hsu) hut ht).1
      have hadd : a + b = ∫ x in s..t, m x :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint hs.le hsu.le (hut.trans ht).le) (hint (hs.trans hsu).le hut.le ht.le)
      have hleft : bandWeight s - bandWeight u = (bandWeight s - bandWeight t) / 2 := by
        linarith
      have hright : bandWeight u - bandWeight t = (bandWeight s - bandWeight t) / 2 := by
        linarith
      have h₁ := ih hs hsu (hut.trans ht)
      have h₂ := ih (hs.trans hsu) hut ht
      rw [hleft] at h₁
      rw [hright] at h₂
      have hmin : ((n : ℝ) + 1) * ((bandWeight s - bandWeight t) / 2) ≤ (min a b) ^ 2 := by
        rcases le_total a b with hab | hba
        · simpa only [min_eq_left hab] using h₁
        · simpa only [min_eq_right hba] using h₂
      have hsquare : (2 * min a b) ^ 2 ≤ (a + b) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg (by norm_num) (le_min ha hb)) (add_nonneg ha hb)).2 (by
          linarith [min_le_left a b, min_le_right a b])
      have hnonneg : 0 ≤ (n : ℝ) * (bandWeight s - bandWeight t) :=
        mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hw.le)
      rw [← hadd, Nat.cast_succ]
      nlinarith only [hmin, hsquare, hnonneg]
  let s : ℝ := 1 / 4
  let t : ℝ := 3 / 4
  have hs : 0 < s := by norm_num [s]
  have hst : s < t := by norm_num [s, t]
  have ht : t < 1 := by norm_num [t]
  have hd : 0 < bandWeight s - bandWeight t := sub_pos.mpr (weight_strictAnti hst)
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ u in s..t, m u) ^ 2 / (bandWeight s - bandWeight t))
  have hgt := (div_lt_iff₀ hd).mp hn
  have hnle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hnle hd.le).trans (hdiv n hs hst ht))) hgt

end OMA.Proof_mo_469748

open OMA.Proof_mo_469748 in
theorem OMA.solution : type_of% @OMA.S_mo_469748.main :=
  ⟨geometric_density, fun t => ⟨interpolant_probability t, interpolant_supported t⟩,
    fun s t _ => transport_lower s t, no_speed_bound⟩
