import OMAStatements.S_mo_154874

open Filter MeasureTheory Topology
open scoped Topology BoundedContinuousFunction ENNReal NNReal

open OMA.S_mo_154874

private theorem tendsto_moment_iff {ι : Type*} {F : Filter ι} {μs : ι → P₁} {μ : P₁} :
    Tendsto μs F (@nhds _ momentTopology μ) ↔
      ∀ g : ℝ →ᵇ ℝ, Tendsto (fun i => test g (μs i)) F (𝓝 (test g μ)) := by
  rw [momentTopology, _root_.nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff, Function.comp_def]

private theorem one_le_weight (x : ℝ) : 1 ≤ weight x :=
  le_add_of_nonneg_right (abs_nonneg x)

private noncomputable def weighted (μ : P₁) : FiniteMeasure ℝ := by
  have hmoment : Integrable (fun x : ℝ => |x|) (μ.val : Measure ℝ) := μ.property
  have hw : Integrable weight (μ.val : Measure ℝ) :=
    (integrable_const (μ := (μ.val : Measure ℝ)) (1 : ℝ)).add hmoment
  exact ⟨(μ.val : Measure ℝ).withDensity (fun x => ENNReal.ofReal (weight x)),
    isFiniteMeasure_withDensity_ofReal hw.2⟩

private theorem weighted_ne_zero (μ : P₁) : weighted μ ≠ 0 := by
  have hle : (μ.val : Measure ℝ) ≤ (weighted μ : Measure ℝ) := by
    change (μ.val : Measure ℝ) ≤ (μ.val : Measure ℝ).withDensity _
    conv_lhs => rw [← withDensity_one (μ := (μ.val : Measure ℝ))]
    apply withDensity_mono
    exact Eventually.of_forall fun x => by
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (weight x)
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (one_le_weight x)
  intro h
  have hmass := hle Set.univ
  rw [h] at hmass
  simp at hmass

-- adapted from `integral_ofRealDensityMeasure` in proofs/erdos-1040.lean
private theorem integral_weighted (g : ℝ →ᵇ ℝ) (μ : P₁) :
    (∫ x, g x ∂(weighted μ : Measure ℝ)) = test g μ := by
  have hw : Measurable weight := by unfold weight; fun_prop
  change (∫ x, g x ∂(μ.val : Measure ℝ).withDensity (fun x => ENNReal.ofReal (weight x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (zero_le_one.trans (one_le_weight x)), smul_eq_mul]

/-- The weak topology of the weighted measures is determined by their normalizations and masses. -/
private noncomputable def normalizedAndMass (μ : P₁) : ProbabilityMeasure ℝ × ℝ≥0 :=
  ((weighted μ).normalize, (weighted μ).mass)

private theorem tendsto_normalizedAndMass_iff {ι : Type*} {F : Filter ι} {μs : ι → P₁}
    {μ : P₁} : Tendsto (normalizedAndMass ∘ μs) F (𝓝 (normalizedAndMass μ)) ↔
      Tendsto μs F (@nhds _ momentTopology μ) := by
  rw [Prod.tendsto_iff, tendsto_moment_iff]
  simp only [Function.comp_apply, normalizedAndMass]
  rw [FiniteMeasure.tendsto_normalize_iff_tendsto
    (μs := fun i => weighted (μs i)) (weighted_ne_zero μ),
    FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [integral_weighted]

private theorem inducing_normalizedAndMass :
    @IsInducing P₁ _ momentTopology inferInstance normalizedAndMass := by
  let : TopologicalSpace P₁ := momentTopology
  refine isInducing_iff_nhds.mpr fun μ => eq_of_forall_le_iff fun F => ?_
  rw [← tendsto_id', ← tendsto_id', tendsto_comap_iff]
  exact tendsto_normalizedAndMass_iff.symm

theorem OMA.solution : type_of% @OMA.S_mo_154874.main := by
  let : TopologicalSpace P₁ := momentTopology
  exact ⟨inducing_normalizedAndMass.firstCountableTopology, fun _ _ => tendsto_moment_iff⟩
