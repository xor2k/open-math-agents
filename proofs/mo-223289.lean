import OMAStatements.S_mo_223289
open OMA.S_mo_223289
open Set Metric MeasureTheory

lemma disk_pair_distance (a b : ℂ) (r t : ℝ)
    (ht : 0 ≤ t) (h : |t - dist a b| < 2 * r) :
    ∃ x ∈ ball a r, ∃ y ∈ ball b r, dist x y = t := by
  let d := dist a b
  have hd : 0 ≤ d := dist_nonneg
  have hab : ‖a - b‖ = d := (dist_eq_norm a b).symm
  obtain ⟨u, hu, he⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ a - b = d • u := by
    by_cases hz : d = 0
    · refine ⟨1, norm_one, ?_⟩
      rw [hz, zero_smul]
      exact norm_eq_zero.mp (hab.trans hz)
    · refine ⟨d⁻¹ • (a - b), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd),
          hab, inv_mul_cancel₀ hz]
      · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  let s := (t - d) / 2
  have hs : |s| < r := by
    dsimp [s]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change |t - d| < 2 * r at h
    linarith
  refine ⟨a + s • u, ?_, b - s • u, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, show (a + s • u) - a = s • u by abel,
      norm_smul, Real.norm_eq_abs, hu, mul_one]
    exact hs
  · rw [mem_ball, dist_eq_norm, show (b - s • u) - b = -(s • u) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hu, mul_one]
    exact hs
  · have he' : (a + s • u) - (b - s • u) = (d + s + s) • u := by
      calc
        _ = (a - b) + s • u + s • u := by abel
        _ = _ := by rw [he, add_smul, add_smul]
    have hds : d + s + s = t := by
      dsimp [s]
      ring
    rw [dist_eq_norm, he', hds, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_223289.main := by
  intro a b r hr
  let S : Set (ℂ × ℂ) := ball a r ×ˢ ball b r
  let f : ℂ × ℂ → ℝ := fun p => dist p.1 p.2
  let μ : Measure ℝ := Measure.map f (volume.restrict S)
  let l := max 0 (dist a b - 2 * r)
  let u := dist a b + 2 * r
  change μ.support = Icc l u
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  have hf : Continuous f := continuous_dist
  have hbound : ∀ p ∈ S, f p ∈ Icc l u := by
    intro p hp
    have hpa : dist p.1 a < r := hp.1
    have hpb : dist p.2 b < r := hp.2
    have h₁ := dist_triangle a p.1 p.2
    have h₂ := dist_triangle a p.2 b
    have h₃ := dist_triangle p.1 a b
    have h₄ := dist_triangle p.1 b p.2
    rw [dist_comm a p.1] at h₁
    rw [dist_comm b p.2] at h₄
    change max 0 (dist a b - 2 * r) ≤ dist p.1 p.2 ∧
      dist p.1 p.2 ≤ dist a b + 2 * r
    exact ⟨max_le dist_nonneg (by linarith), by linarith⟩
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    rw [mem_ae_iff]
    change (Measure.map f (volume.restrict S)) (Icc l u)ᶜ = 0
    have hm : MeasurableSet (Icc l u)ᶜ := isClosed_Icc.isOpen_compl.measurableSet
    rw [Measure.map_apply hf.measurable hm, Measure.restrict_apply (hf.measurable hm)]
    have hempty : f ⁻¹' (Icc l u)ᶜ ∩ S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp.1 (hbound p hp.2)
    rw [hempty, measure_empty]
  · have hlu : l < u := by
      have hd : 0 ≤ dist a b := dist_nonneg
      change max 0 (dist a b - 2 * r) < dist a b + 2 * r
      exact max_lt (by linarith) (by linarith)
    rw [← closure_Ioo hlu.ne]
    apply closure_minimal ?_ Measure.isClosed_support
    intro t ht
    have ht₀ : 0 ≤ t := le_trans (le_max_left _ _) ht.1.le
    have ht₁ : dist a b - 2 * r < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    have ht₂ : t < dist a b + 2 * r := ht.2
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      disk_pair_distance a b r t ht₀ (abs_lt.mpr ⟨by linarith, by linarith⟩)
    apply (Measure.mem_support_iff_forall t).mpr
    intro U hU
    obtain ⟨V, hVU, hV, htV⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    change 0 < (Measure.map f (volume.restrict S)) V
    rw [Measure.map_apply hf.measurable hV.measurableSet,
      Measure.restrict_apply (hf.measurable hV.measurableSet)]
    apply (hV.preimage hf |>.inter hS).measure_pos volume
    exact ⟨(x, y), (show dist x y ∈ V from hxy.symm ▸ htV), ⟨hx, hy⟩⟩
