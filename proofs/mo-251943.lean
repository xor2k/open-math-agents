import OMAStatements.S_mo_251943

open OMA.S_mo_251943
open MeasureTheory Set

private lemma mo251943_slice_x {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (x y : ℝ) :
    HasDerivAt (fun t => g (t, y)) (fderiv ℝ g (x, y) (1, 0)) x := by
  have h := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hg (x, y)).hasFDerivAt.comp_hasDerivAt x h

private lemma mo251943_slice_y {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g)
    (x y : ℝ) :
    HasDerivAt (fun t => g (x, t)) (fderiv ℝ g (x, y) (0, 1)) y := by
  have h := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (hg (x, y)).hasFDerivAt.comp_hasDerivAt y h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251943.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hpa, hpb, hcurl⟩ :=
    h (fun _ => 1) contDiff_const ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let A (p : ℝ × ℝ) := fderiv ℝ a p (0, 1)
  let B (p : ℝ × ℝ) := fderiv ℝ b p (1, 0)
  change ∀ p : ℝ × ℝ, B p - A p = 1 at hcurl
  have hA : Continuous A := (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hB : Continuous B := (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hlineA (x : ℝ) : ∫ t in Ioc (0 : ℝ) 1, A (x, t) = 0 := by
    have hc : Continuous (fun t => A (x, t)) :=
      hA.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    calc
      (∫ t in (0 : ℝ)..1, A (x, t)) = a (x, 1) - a (x, 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => mo251943_slice_y (ha.differentiable (by simp)) x t)
          (hc.intervalIntegrable 0 1)
      _ = 0 := sub_eq_zero.mpr (by simpa only [zero_add] using hpa.2 x 0)
  have hlineB (y : ℝ) : ∫ t in Ioc (0 : ℝ) 1, B (t, y) = 0 := by
    have hc : Continuous (fun t => B (t, y)) :=
      hB.comp (continuous_id.prodMk continuous_const)
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    calc
      (∫ t in (0 : ℝ)..1, B (t, y)) = b (1, y) - b (0, y) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => mo251943_slice_x (hb.differentiable (by simp)) t y)
          (hc.intervalIntegrable 0 1)
      _ = 0 := sub_eq_zero.mpr (by simpa only [zero_add] using hpb.1 0 y)
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hintegrable (g : ℝ × ℝ → ℝ) (hg : Continuous g) : Integrable g (μ.prod μ) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    have hc : IntegrableOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
        ((volume : Measure ℝ).prod volume) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hg.continuousOn
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have htotalA : (∫ p, A p ∂(μ.prod μ)) = 0 := by
    rw [integral_prod A (hintegrable A hA)]
    change (∫ x, (∫ t in Ioc (0 : ℝ) 1, A (x, t)) ∂μ) = 0
    simp only [hlineA, integral_zero]
  have htotalB : (∫ p, B p ∂(μ.prod μ)) = 0 := by
    rw [integral_prod_symm B (hintegrable B hB)]
    change (∫ y, (∫ t in Ioc (0 : ℝ) 1, B (t, y)) ∂μ) = 0
    simp only [hlineB, integral_zero]
  have htotal : (∫ p, B p - A p ∂(μ.prod μ)) = 0 := by
    rw [integral_sub (hintegrable B hB) (hintegrable A hA), htotalB, htotalA, sub_self]
  simp only [hcurl] at htotal
  have hmass : (∫ _ : ℝ × ℝ, (1 : ℝ) ∂(μ.prod μ)) = 1 := by
    rw [integral_prod (fun _ : ℝ × ℝ => (1 : ℝ)) (hintegrable _ continuous_const)]
    simp [μ, Measure.real, Measure.restrict_apply, Real.volume_Ioc]
  exact one_ne_zero (hmass.symm.trans htotal)
