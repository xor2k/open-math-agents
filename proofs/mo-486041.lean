import OMAStatements.S_mo_486041

open Set Filter MeasureTheory BrownianExitContinuity
open scoped Topology

private theorem continuousAt_stoppedPair (p : ℝ → ℝ) (hp : Continuous p) (T R x : ℝ)
    (hT : 0 ≤ T) (cross : strictCrossing p T R x) :
    ContinuousAt (stoppedTime p T R) x ∧ ContinuousAt (stoppedPair p T R) x := by
  have terminal (y : ℝ) : T ∈ candidates p T R y := mem_insert _ _
  have least (y : ℝ) : IsLeast (candidates p T R y) (stoppedTime p T R y) := by
    have h : Continuous (fun t => |y + p t|) := (continuous_const.add hp).abs
    have hcompact : IsCompact (candidates p T R y) := by
      change IsCompact (insert T (Icc 0 T ∩ (fun t => |y + p t|) ⁻¹' Ici R))
      exact (isCompact_Icc.inter_right (isClosed_Ici.preimage h)).insert T
    exact hcompact.isLeast_sInf ⟨T, terminal y⟩
  have nonneg (y : ℝ) : 0 ≤ stoppedTime p T R y := by
    rcases mem_insert_iff.mp (least y).1 with hy | hy
    · rw [hy]
      exact hT
    · exact hy.1.1
  have capped (y : ℝ) : stoppedTime p T R y ≤ T := (least y).2 (terminal y)
  have htime : ContinuousAt (stoppedTime p T R) x := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      by_cases ha0 : a < 0
      · exact Eventually.of_forall fun y => ha0.trans_le (nonneg y)
      have haT : a < T := ha.trans_le (capped x)
      -- The absolute position has a maximum strictly below R on [0, a].
      have interior (t : ℝ) (ht : t ∈ Icc 0 a) : |x + p t| < R := by
        by_contra! h
        have hmem : t ∈ candidates p T R x :=
          mem_insert_of_mem _ ⟨⟨ht.1, ht.2.trans haT.le⟩, h⟩
        exact (not_le_of_gt ha) (((least x).2 hmem).trans ht.2)
      obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, left_mem_Icc.mpr (le_of_not_gt ha0)⟩ (continuous_const.add hp).abs.continuousOn
      have hnear : ∀ᶠ y in 𝓝 x, |y - x| < R - |x + p m| :=
        (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt_const
          (by simpa using sub_pos.mpr (interior m hm))
      filter_upwards [hnear] with y hy
      apply lt_of_not_ge
      intro hya
      rcases mem_insert_iff.mp (least y).1 with heq | hhit
      · rw [heq] at hya
        exact (not_le_of_gt haT) hya
      · have hm' : |x + p (stoppedTime p T R y)| ≤ |x + p m| :=
          hmax ⟨hhit.1.1, hya⟩
        have htriangle : |y + p (stoppedTime p T R y)| ≤
            |y - x| + |x + p (stoppedTime p T R y)| := by
          rw [show y + p (stoppedTime p T R y) = (y - x) + (x + p (stoppedTime p T R y)) by ring]
          exact abs_add_le _ _
        linarith [hhit.2]
    · intro b hb
      by_cases hbT : b ≤ T
      -- A strict crossing persists when the starting point varies in a neighborhood.
      · obtain ⟨t, ht, htb, hcross⟩ := cross b hb hbT
        have hnear : ∀ᶠ y in 𝓝 x, R < |y + p t| :=
          (continuous_id.add continuous_const).abs.continuousAt.eventually_const_lt hcross
        filter_upwards [hnear] with y hy
        have hmem : t ∈ candidates p T R y := mem_insert_of_mem _ ⟨ht, hy.le⟩
        exact ((least y).2 hmem).trans_lt htb
      · exact Eventually.of_forall fun y => (capped y).trans_lt (lt_of_not_ge hbT)
  exact ⟨htime, htime.prodMk (continuousAt_id.add (hp.continuousAt.comp htime))⟩

theorem OMA.solution : type_of% @OMA.S_mo_486041.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousAt_stoppedPair
  · intro Ω _ μ _ path T R x hT regular test hc B bound meas
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · exact Eventually.of_forall fun y => (hc.measurable.comp (meas y)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all μ fun ω => bound (stoppedPair (path ω) T R y)
    · exact integrable_const B
    · exact regular.mono fun ω h =>
        hc.continuousAt.comp (continuousAt_stoppedPair (path ω) h.1 T R x hT h.2).2
  · intro d u t ht
    have hpow : t * t ^ (-(3 : ℝ) / 2) = t ^ (-(1 : ℝ) / 2) := by
      rw [mul_comm, ← Real.rpow_add_one ht.ne']
      norm_num
    unfold hitShape weightedShape
    calc
      _ = d * (t * t ^ (-(3 : ℝ) / 2)) *
          (Real.exp (u ^ 2 / (2 * t)) * Real.exp (-d ^ 2 / (2 * t))) := by ring
      _ = _ := by rw [hpow, ← Real.exp_add, ← add_div, sub_eq_add_neg]
  · intro d T hT
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) (Ioo 0 T) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 (by norm_num)
    have heq : weightedShape d d = fun t => d * t ^ (-(1 : ℝ) / 2) := by
      funext t
      simp [weightedShape]
    rw [heq]
    exact Integrable.const_mul hpow d
  · intro d u T hd hu hT hint
    let c : ℝ := (u ^ 2 - d ^ 2) / 2
    have hc : 0 < c :=
      div_pos (sub_pos.mpr ((sq_lt_sq₀ hd.le (hd.trans hu).le).2 hu)) (by norm_num)
    -- On (0, min T 1) the weighted shape dominates a positive multiple of 1/t.
    let s : ℝ := min T 1
    have hs : 0 < s := lt_min hT zero_lt_one
    have hsmall : IntegrableOn (weightedShape d u) (Ioo 0 s) :=
      hint.mono_set (Ioo_subset_Ioo_right (min_le_left T 1))
    have hscaled : Integrable (fun t => (d * c)⁻¹ * weightedShape d u t)
        (volume.restrict (Ioo 0 s)) := Integrable.const_mul hsmall _
    have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioo 0 s) := by
      apply hscaled.mono' measurable_inv.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2.le.trans (min_le_right T 1)
      have hone : 1 ≤ t ^ (-(1 : ℝ) / 2) := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (show -(1 : ℝ) / 2 ≤ 0 by norm_num)
      have hexp : c / t ≤ Real.exp ((u ^ 2 - d ^ 2) / (2 * t)) := by
        rw [← div_div]
        change c / t ≤ Real.exp (c / t)
        linarith only [Real.add_one_le_exp (c / t)]
      have hlower : (d * c) * t⁻¹ ≤ weightedShape d u t := by
        unfold weightedShape
        calc
          _ = (d * 1) * (c / t) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hone hd.le) hexp
            (by positivity) (by positivity)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht0.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ (mul_pos hd hc)).2 (by rwa [mul_comm])
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 s) := by
      simpa only [Real.rpow_neg_one] using hinv
    exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hs).1 hpow)
  · intro d D hd hD
    have hD0 : 0 < D := hd.trans hD
    let c : ℝ := D ^ 2 - d ^ 2
    have hc : 0 < c := sub_pos.mpr ((sq_lt_sq₀ hd.le hD0.le).2 hD)
    let A : ℝ := 2 * D / d
    have hA : 0 < A := by
      dsimp [A]
      positivity
    refine ⟨c / (2 * A), by positivity, ?_⟩
    intro t ht htδ
    have hlarge : A ≤ c / (2 * t) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        A * (2 * t) = t * (2 * A) := by ring
        _ ≤ c := (le_div_iff₀ (by positivity)).1 htδ
    have hexp : A ≤ Real.exp (c / (2 * t)) := by
      linarith only [hlarge, Real.add_one_le_exp (c / (2 * t))]
    have hratio : D * Real.exp (-(c / (2 * t))) ≤ d / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).2
      have hAeq : d / 2 * A = D := by
        dsimp [A]
        field_simp
      simpa only [hAeq] using mul_le_mul_of_nonneg_left hexp (show 0 ≤ d / 2 by positivity)
    -- The longer-distance shape has the same power of t and an extra exponential factor.
    have hsplit : -D ^ 2 / (2 * t) = -(c / (2 * t)) + -d ^ 2 / (2 * t) := by
      dsimp [c]
      ring
    unfold hitShape
    rw [hsplit, Real.exp_add]
    let factor := t ^ (-(3 : ℝ) / 2) * Real.exp (-d ^ 2 / (2 * t))
    calc
      _ = (D * Real.exp (-(c / (2 * t)))) * factor := by
        dsimp [factor]
        ring
      _ ≤ (d / 2) * factor := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by
        dsimp [factor]
        ring
