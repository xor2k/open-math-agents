import OMAStatements.S_mo_348715

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal ENNReal Topology

namespace OMA.Mo348715

universe u

private abbrev TestIndex := Finset ℕ × ℕ

/-- Thickened indicators of finite intersections of complements of basis opens separate
probability measures. -/
private theorem exists_separating_functions {E : Type u} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] :
    ∃ f : TestIndex → E →ᵇ ℝ, (∀ i, ‖f i‖ ≤ 1) ∧
      ∀ ⦃μ ν : ProbabilityMeasure E⦄,
        (∀ i, (∫ x, f i x ∂μ.toMeasure) = ∫ x, f i x ∂ν.toMeasure) → μ = ν := by
  classical
  obtain ⟨B, hB⟩ := exists_seq_basis (α := E)
  let F (s : Finset ℕ) : Set E := ⋂ n ∈ s, (B n)ᶜ
  have hF (s : Finset ℕ) : IsClosed (F s) :=
    isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      (hB.isOpen (mem_range_self n)).isClosed_compl
  have hgen : ‹MeasurableSpace E› = MeasurableSpace.generateFrom (range F) := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := E), hB.borel_eq_generateFrom]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨n, rfl⟩
      apply MeasurableSet.of_compl
      exact MeasurableSpace.measurableSet_generateFrom ⟨{n}, by simp [F]⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s, rfl⟩
      exact (hF s).measurableSet
  have hPi : IsPiSystem (range F) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
    exact ⟨s ∪ t, by simpa [F] using biInter_union (↑s) (↑t) (fun n ↦ (B n)ᶜ)⟩
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let f (i : TestIndex) : E →ᵇ ℝ :=
    (thickenedIndicator (hδ i.2) (F i.1)).comp (↑) NNReal.isometry_coe.lipschitz
  refine ⟨f, fun i ↦ (BoundedContinuousFunction.norm_le zero_le_one).2 (fun x ↦ ?_), ?_⟩
  · change ‖(thickenedIndicator (hδ i.2) (F i.1) x : ℝ)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact_mod_cast thickenedIndicator_le_one (hδ i.2) (F i.1) x
  · intro μ ν heq
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_generate_finite _ hgen hPi ?_ (by simp)
    rintro _ ⟨s, rfl⟩
    have tendsto_integrals (ρ : ProbabilityMeasure E) :
        Tendsto (fun n ↦ ∫ x, f (s, n) x ∂ρ.toMeasure) atTop (𝓝 (ρ.toMeasure.real (F s))) :=
      tendsto_integral_thickenedIndicator_of_isClosed ρ.toMeasure (hF s) hδ
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hμ := tendsto_integrals μ
    have hν := tendsto_integrals ν
    have hseq : (fun n ↦ ∫ x, f (s, n) x ∂μ.toMeasure) =
        fun n ↦ ∫ x, f (s, n) x ∂ν.toMeasure := funext fun n ↦ heq (s, n)
    rw [hseq] at hμ
    rw [← ofReal_measureReal (μ := μ.toMeasure) (s := F s),
      ← ofReal_measureReal (μ := ν.toMeasure) (s := F s), tendsto_nhds_unique hμ hν]

private abbrev HilbertSpace := lp (fun _ : TestIndex ↦ ℝ) 2

private noncomputable def weight (i : TestIndex) : ℝ :=
  (1 / 2) ^ Encodable.encode i

private theorem weight_pos (i : TestIndex) : 0 < weight i := by
  unfold weight
  positivity

section Embedding

variable {E : Type u} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def vectorTerm (f : TestIndex → E →ᵇ ℝ) (i : TestIndex)
    (μ : ProbabilityMeasure E) : HilbertSpace :=
  lp.single 2 i (weight i * ∫ x, f i x ∂μ.toMeasure)

/-- The weighted integrals are the coordinates of a vector in ℓ². -/
private noncomputable def integralVector (f : TestIndex → E →ᵇ ℝ)
    (μ : ProbabilityMeasure E) : HilbertSpace :=
  ∑' i, vectorTerm f i μ

private theorem norm_vectorTerm_le (f : TestIndex → E →ᵇ ℝ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (i : TestIndex) (μ : ProbabilityMeasure E) : ‖vectorTerm f i μ‖ ≤ weight i := by
  rw [vectorTerm, lp.norm_single (p := 2) (by norm_num), norm_mul,
    Real.norm_of_nonneg (weight_pos i).le]
  calc
    _ ≤ weight i * 1 := mul_le_mul_of_nonneg_left
      (((f i).norm_integral_le_norm μ.toMeasure).trans (hf i)) (weight_pos i).le
    _ = _ := mul_one _

private theorem continuous_integralVector (f : TestIndex → E →ᵇ ℝ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    Continuous (integralVector f) := by
  refine continuous_tsum (fun i ↦ ?_) summable_geometric_two_encode (norm_vectorTerm_le f hf)
  exact (lp.isometry_single (E := fun _ : TestIndex ↦ ℝ) (p := 2) i).continuous.comp
    (continuous_const.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f i)))

private theorem integralVector_apply (f : TestIndex → E →ᵇ ℝ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (μ : ProbabilityMeasure E) (i : TestIndex) :
    integralVector f μ i = weight i * ∫ x, f i x ∂μ.toMeasure := by
  classical
  have hs : Summable fun j ↦ vectorTerm f j μ :=
    summable_geometric_two_encode.of_norm_bounded fun j ↦ norm_vectorTerm_le f hf j μ
  let ev := lp.evalCLM ℝ (fun _ : TestIndex ↦ ℝ) 2 i
  change ev (∑' j, vectorTerm f j μ) = _
  rw [ev.map_tsum hs, tsum_eq_single i]
  · exact lp.single_apply_self (E := fun _ : TestIndex ↦ ℝ) 2 i _
  · intro j hj
    exact lp.single_apply_ne (E := fun _ : TestIndex ↦ ℝ) 2 j _ hj.symm

private theorem integralVector_mixture (f : TestIndex → E →ᵇ ℝ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (a b : ℝ≥0) (hab : a + b = 1) (μ ν : ProbabilityMeasure E) :
    integralVector f (S_mo_348715.mixture a b hab μ ν) =
      (a : ℝ) • integralVector f μ + (b : ℝ) • integralVector f ν := by
  apply lp.ext
  funext i
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    integralVector_apply f hf]
  change weight i * (∫ x, f i x ∂((a : ℝ≥0∞) • μ.toMeasure + (b : ℝ≥0∞) • ν.toMeasure)) = _
  rw [integral_add_measure ((f i).integrable μ.toMeasure |>.smul_measure ENNReal.coe_ne_top)
    ((f i).integrable ν.toMeasure |>.smul_measure ENNReal.coe_ne_top)]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
  ring

end Embedding

end OMA.Mo348715

open OMA.Mo348715

theorem OMA.solution : type_of% @OMA.S_mo_348715.main := by
  intro E _ _ _ _ _
  obtain ⟨f, hf, separates⟩ := exists_separating_functions (E := E)
  let v := integralVector f
  have hv : Continuous v := continuous_integralVector f hf
  have hinj : Function.Injective v := by
    intro μ ν heq
    apply separates
    intro i
    have hi := congrArg (fun z : HilbertSpace ↦ z i) heq
    change integralVector f μ i = integralVector f ν i at hi
    rw [integralVector_apply f hf, integralVector_apply f hf] at hi
    exact mul_left_cancel₀ (weight_pos i).ne' hi
  refine ⟨MetricSpace.induced v hinj inferInstance, ?_, ?_⟩
  · change Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E ↦
      dist (v p.1) (v p.2))
    exact (hv.comp continuous_fst).dist (hv.comp continuous_snd)
  · intro Q θ hne hcompact hconv
    have hconv' : Convex ℝ (v '' Q) := by
      rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
      let a' : ℝ≥0 := ⟨a, ha⟩
      let b' : ℝ≥0 := ⟨b, hb⟩
      have hab' : a' + b' = 1 := Subtype.ext hab
      exact ⟨_, hconv hμ hν a' b' hab', integralVector_mixture f hf a' b' hab' μ ν⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
      (hne.image v) (hcompact.image hv).isComplete hconv' (v θ)
    have hinner := (norm_eq_iInf_iff_real_inner_le_zero hconv' (mem_image_of_mem v hp)).1 hmin
    refine ⟨p, hp, fun μ hμ ↦ ?_⟩
    have hangle := hinner (v μ) (mem_image_of_mem v hμ)
    change dist (v p) (v θ) ^ 2 + dist (v μ) (v p) ^ 2 ≤ dist (v μ) (v θ) ^ 2
    rw [dist_comm (v p) (v θ), dist_comm (v μ) (v θ)]
    simp only [dist_eq_norm]
    have hsub : v θ - v μ = (v θ - v p) - (v μ - v p) := by abel
    rw [hsub, norm_sub_sq_real (v θ - v p) (v μ - v p)]
    linarith only [hangle]
