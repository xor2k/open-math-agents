import OMAStatements.S_mo_370684

open Set MeasureTheory OMA.S_mo_370684
open scoped ENNReal NNReal

namespace ChartBounds

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ] {n : ℕ}

private def Bound (μ : Measure M) (F : Set (M → ℝ)) (s : Set M) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0, ∀ b : ℝ, b ≤ a → ∀ φ ∈ F,
    (∫⁻ x in s, ENNReal.ofReal (Real.exp (-b * φ x)) ∂μ) ≤ C

private lemma patch (P : ChartPatch M n μ) (hl : LocalEstimate n)
    (A : ℝ≥0) (F : Set (M → ℝ))
    (hc : ∀ φ ∈ F, Continuous φ)
    (hn : ∀ φ ∈ F, ∀ x, φ x ≤ 0)
    (hi : ∀ φ ∈ F, (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) ≤ A)
    (hp : ∀ φ ∈ F, SmoothPSHOn (chartPotential P.chart P.potential φ)
        (Metric.ball P.center (5 * P.radius))) :
    Bound μ F P.domain := by
  classical
  have hm : 0 < μ P.domain := P.mass_pos
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt
    (ENNReal.div_ne_top (show (A : ℝ≥0∞) ≠ ∞ from ENNReal.coe_ne_top) hm.ne')
  rw [ENNReal.div_lt_iff (.inl hm.ne') (.inl (measure_ne_top μ P.domain))] at hN
  let K : ℝ := P.potential_bound
  have hr := P.radius_pos
  obtain ⟨a, ha, C, hC⟩ := hl (4 * P.radius) (by positivity) (N + K) K
  refine ⟨a, ha, (Real.exp (a * K)).toNNReal * (P.density_bound * C), ?_⟩
  intro b hb φ hφ
  have hd : MeasurableSet P.domain :=
    (P.chart.isOpen_inter_preimage Metric.isOpen_ball).measurableSet
  have hex : ∃ x ∈ P.domain, -φ x ≤ (N : ℝ) := by
    by_contra! h
    apply hN.not_ge
    calc
      _ = ∫⁻ _ in P.domain, ENNReal.ofReal (N : ℝ) ∂μ := by
        rw [setLIntegral_const, ENNReal.ofReal_natCast]
      _ ≤ ∫⁻ x in P.domain, ENNReal.ofReal (-φ x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hd] with x hx
        exact ENNReal.ofReal_le_ofReal (h x hx).le
      _ ≤ _ := (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hi φ hφ)
  obtain ⟨x, hx, hxφ⟩ := hex
  let z := P.chart x
  let f := chartPotential P.chart P.potential φ
  have hz : dist z P.center < P.radius := hx.2
  have hsub : Metric.ball z (4 * P.radius) ⊆ Metric.ball P.center (5 * P.radius) := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w z P.center]
  have hsmall : Metric.ball P.center P.radius ⊆ Metric.ball z (4 * P.radius / 2) := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    linarith [dist_triangle w P.center z, dist_comm P.center z]
  have heq (w) (hw : w ∈ P.chart.target) :
      f w = φ (P.chart.symm w) + P.potential w := by
    simp [f, chartPotential, hw]
  have hbound := hC z f
    ⟨(hp φ hφ).1.mono hsub, fun w hw => (hp φ hφ).2 w (hsub hw)⟩
    (by
      have hw := hsub (Metric.mem_ball_self (show 0 < 4 * P.radius by positivity))
      rw [heq z (P.large_ball hw)]
      unfold z
      rw [P.chart.left_inv hx.1]
      have h : -K ≤ P.potential (P.chart x) := (abs_le.mp (P.abs_potential_le _ hw)).1
      linarith)
    (by
      intro w hw
      rw [heq w (P.large_ball (hsub hw))]
      exact (add_le_of_nonpos_left (hn φ hφ _)).trans
        (abs_le.mp (P.abs_potential_le _ (hsub hw))).2)
  let g := fun w => ENNReal.ofReal (Real.exp (-a * f w))
  have hf : Measurable f := by
    unfold f chartPotential
    exact ContinuousOn.measurable_piecewise
      (((hc φ hφ).comp_continuousOn P.chart.continuousOn_symm).add P.potential_cont)
      continuous_const.continuousOn P.chart.open_target.measurableSet
  have hg : Measurable g := by
    unfold g
    fun_prop
  have he : Measurable (chartCoord P.chart) := by
    unfold chartCoord
    exact ContinuousOn.measurable_piecewise P.chart.continuousOn
      continuous_const.continuousOn P.chart.open_source.measurableSet
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  change _ ≤ ENNReal.ofReal (Real.exp (a * K)) * _
  calc
    _ ≤ ∫⁻ y in P.domain, ENNReal.ofReal (Real.exp (a * K)) *
          g (chartCoord P.chart y) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hd] with y hy
      have hw : P.chart y ∈ Metric.ball P.center (5 * P.radius) :=
        Metric.ball_subset_ball (by linarith : P.radius ≤ 5 * P.radius) hy.2
      have hyK : P.potential (P.chart y) ≤ K := (abs_le.mp (P.abs_potential_le _ hw)).2
      have hyc : chartCoord P.chart y = P.chart y := by simp [chartCoord, hy.1]
      unfold g
      rw [hyc, heq _ (P.large_ball hw), P.chart.left_inv hy.1,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (neg_nonneg.mpr (hn φ hφ y)),
        mul_le_mul_of_nonneg_left hyK ha.le]
    _ ≤ _ := by
      rw [lintegral_const_mul _ (show Measurable (fun y => g (chartCoord P.chart y)) from hg.comp he), ← lintegral_map hg he]
      apply mul_le_mul_right
      refine (lintegral_mono' P.map_le le_rfl).trans ?_
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_right ((lintegral_mono_set hsmall).trans hbound) _

end ChartBounds

open ChartBounds

theorem OMA.solution : type_of% @OMA.S_mo_370684.main := by
  classical
  intro n _ hl M _ _ _ _ μ _ ι P hcover A F hc hn hi hp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j => (P j).domain)
    (fun j => (P j).chart.isOpen_inter_preimage Metric.isOpen_ball) hcover.ge
  have hall (t : Finset ι) : Bound μ F (⋃ j ∈ t, (P j).domain) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨1, one_pos, 0, ?_⟩
      simp
    | @insert j t _ ih =>
      rw [Finset.set_biUnion_insert]
      obtain ⟨a, ha, C, hC⟩ := patch (P j) hl A F hc hn hi (fun φ hφ => hp φ hφ j)
      obtain ⟨d, hd, D, hD⟩ := ih
      refine ⟨min a d, lt_min ha hd, C + D, ?_⟩
      intro b hb φ hφ
      rw [ENNReal.coe_add]
      exact (lintegral_union_le _ _ _).trans (add_le_add
        (hC b (le_min_iff.mp hb).1 φ hφ) (hD b (le_min_iff.mp hb).2 φ hφ))
  obtain ⟨a, ha, C, hC⟩ := hall s
  refine ⟨a, ha, C, fun φ hφ => ?_⟩
  simpa only [Set.eq_univ_of_univ_subset hs, Measure.restrict_univ] using hC a le_rfl φ hφ
