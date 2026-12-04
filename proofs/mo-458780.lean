import OMAStatements.S_mo_458780

open OMA.S_mo_458780
open Set MeasureTheory Filter

lemma dini_tail_limit (g : ℝ → ℝ) (hg : IntegrableOn g (Ioc 0 1)) :
    Tendsto (fun r : ℝ => ∫ t in Ioc (0 : ℝ) (Real.sqrt r), g t)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hi : IntervalIntegrable g volume 0 1 := ⟨hg, by simp⟩
  have hc : ContinuousWithinAt (fun b : ℝ => ∫ t in (0 : ℝ)..b, g t) (Icc 0 1) 0 :=
    intervalIntegral.continuousWithinAt_primitive (by simp) (by simpa using hi)
  have he : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have hs : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Icc 0 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hsc : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.continuousWithinAt
      simpa only [Real.sqrt_zero] using hsc
    · filter_upwards [he] with r hr
      exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hr.le).trans_eq Real.sqrt_one⟩
  have ht := hc.tendsto.comp hs
  simpa only [Function.comp_def, intervalIntegral.integral_of_le (Real.sqrt_nonneg _),
    intervalIntegral.integral_same] using ht

lemma dini_log_comparison (g : ℝ → ℝ) (c r : ℝ)
    (hg : IntegrableOn g (Ioc 0 1))
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ g t)
    (hle : ∀ t : ℝ, r < t → c / t ≤ g t)
    (hr : 0 < r) (hr1 : r < 1) :
    c * Real.log (1 / r) ≤ 2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), g t := by
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hrs : r ≤ Real.sqrt r := by
    have hsq := Real.sq_sqrt hr.le
    have hs1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr1.le).trans_eq Real.sqrt_one
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hs1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr1.le).trans_eq Real.sqrt_one
  have hz : (0 : ℝ) ∉ uIcc r (Real.sqrt r) := by
    rw [uIcc_of_le hrs]
    exact fun h => (not_le_of_gt hr) h.1
  have hci : IntervalIntegrable (fun t : ℝ => c / t) volume r (Real.sqrt r) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id (fun t ht => by
      rw [uIcc_of_le hrs] at ht
      exact ne_of_gt (hr.trans_le ht.1))
  have hsub : Ioc r (Real.sqrt r) ⊆ Ioc (0 : ℝ) (Real.sqrt r) :=
    fun _ ht => ⟨hr.trans ht.1, ht.2⟩
  have hgi : IntegrableOn g (Ioc (0 : ℝ) (Real.sqrt r)) :=
    hg.mono_set (fun _ ht => ⟨ht.1, ht.2.trans hs1⟩)
  have hm : (∫ t in Ioc r (Real.sqrt r), c / t) ≤
      ∫ t in Ioc (0 : ℝ) (Real.sqrt r), g t := by
    calc
      (∫ t in Ioc r (Real.sqrt r), c / t) ≤ ∫ t in Ioc r (Real.sqrt r), g t := by
        apply integral_mono_ae hci.1 (hgi.mono_set hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hle t ht.1
      _ ≤ ∫ t in Ioc (0 : ℝ) (Real.sqrt r), g t := by
        apply setIntegral_mono_set hgi
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hpos t ht.1
        · exact Filter.Eventually.of_forall (fun _ ht => hsub ht)
  have hlog : Real.log (Real.sqrt r / r) = Real.log (1 / r) / 2 := by
    rw [Real.log_div hs.ne' hr.ne', Real.log_sqrt hr.le, Real.log_div one_ne_zero hr.ne',
      Real.log_one]
    ring
  have hv : (∫ t in Ioc r (Real.sqrt r), c / t) =
      c * (Real.log (1 / r) / 2) := by
    rw [← intervalIntegral.integral_of_le hrs]
    calc
      (∫ t in r..(Real.sqrt r), c / t) = c * ∫ t in r..(Real.sqrt r), t⁻¹ := by
        simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_inv hz, hlog]
  rw [hv] at hm
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_458780.main := by
  intro X _ s f hb hi
  obtain ⟨M, hM⟩ := hb
  let A (r : ℝ) : Set ℝ :=
    insert 0 {a | ∃ x ∈ s, ∃ y ∈ s, dist x y ≤ r ∧ a = |f x - f y|}
  have hzero (r : ℝ) : 0 ∈ A r := mem_insert _ _
  have hbdd (r : ℝ) : BddAbove (A r) := by
    refine ⟨max 0 (M + M), ?_⟩
    intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact le_max_left _ _
    · rcases ha with ⟨x, hx, y, hy, _, rfl⟩
      calc
        |f x - f y| ≤ |f x| + |f y| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f x) (-f y)
        _ ≤ M + M := add_le_add (hM x hx) (hM y hy)
        _ ≤ max 0 (M + M) := le_max_right _ _
  have hnonneg (r : ℝ) : 0 ≤ modulus s f r := le_csSup (hbdd r) (hzero r)
  have hmono : Monotone (modulus s f) := by
    intro r t hrt
    apply csSup_le ⟨0, hzero r⟩
    intro a ha
    apply le_csSup (hbdd t)
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact hzero t
    · obtain ⟨x, hx, y, hy, hd, he⟩ := ha
      exact mem_insert_of_mem _ ⟨x, hx, y, hy, hd.trans hrt, he⟩
  have hinc (r : ℝ) (x : X) (hx : x ∈ s) (y : X) (hy : y ∈ s)
      (hd : dist x y ≤ r) : |f x - f y| ≤ modulus s f r :=
    le_csSup (hbdd r) (mem_insert_of_mem _ ⟨x, hx, y, hy, hd, rfl⟩)
  have hbound (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      modulus s f r * Real.log (1 / r) ≤
        2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), modulus s f t / t :=
    dini_log_comparison _ _ r hi
      (fun t ht => div_nonneg (hnonneg t) ht.le)
      (fun t ht => div_le_div_of_nonneg_right (hmono ht.le) (hr.trans ht).le) hr hr1
  have hlog (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : 0 ≤ Real.log (1 / r) :=
    Real.log_nonneg ((le_div_iff₀ hr).2 (by simpa using hr1.le))
  refine ⟨hbound, ?_, ?_⟩
  · have htail := dini_tail_limit _ hi
    have ht : Tendsto
        (fun r : ℝ => 2 * ∫ t in Ioc (0 : ℝ) (Real.sqrt r), modulus s f t / t)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul htail
    have he : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r ∈ Ioi 0 ∩ Iio 1 :=
      eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · filter_upwards [he] with r hr
      exact mul_nonneg (hnonneg r) (hlog r hr.1 hr.2)
    · filter_upwards [he] with r hr
      exact hbound r hr.1 hr.2
  · intro r hr hr1 x hx y hy hd
    exact (mul_le_mul_of_nonneg_right (hinc r x hx y hy hd) (hlog r hr hr1)).trans
      (hbound r hr hr1)
