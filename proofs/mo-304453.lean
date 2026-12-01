import OMAStatements.S_mo_304453

open MeasureTheory
open scoped ENNReal

open OMA.S_mo_304453

private theorem boundedDerivative_iff_dominated {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    BoundedDerivative μ ν ↔ Dominated μ ν := by
  -- adapted from `pushforward_density` in mo-132316.lean
  have hDensity : μ = ν.withDensity (μ.rnDeriv ν) :=
    (Measure.withDensity_rnDeriv_eq _ _ h).symm
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    change μ ≤ (C : ℝ≥0∞) • ν
    calc
      μ = ν.withDensity (μ.rnDeriv ν) := hDensity
      _ ≤ ν.withDensity (fun _ ↦ (C : ℝ≥0∞)) := withDensity_mono hC
      _ = (C : ℝ≥0∞) • ν := withDensity_const C
  · rintro ⟨C, hC⟩
    refine ⟨C, ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) ?_⟩
    intro s hs _
    rw [← withDensity_apply _ hs, ← hDensity, setLIntegral_const]
    simpa only [Measure.smul_apply, smul_eq_mul] using hC s

private theorem dominated_trans {X : Type*} [MeasurableSpace X] {μ ν ξ : Measure X}
    (hμν : Dominated μ ν) (hνξ : Dominated ν ξ) : Dominated μ ξ := by
  obtain ⟨A, hA⟩ := hμν
  obtain ⟨B, hB⟩ := hνξ
  refine ⟨A * B, ?_⟩
  rw [ENNReal.coe_mul, ← smul_smul]
  exact hA.trans (smul_le_smul_left (A : ℝ≥0∞) hB)

private theorem dominated_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {μ ν : Measure X} (h : Dominated μ ν) :
    Dominated (μ.map f) (ν.map f) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, by simpa only [Measure.map_smul] using Measure.map_mono hC hf⟩

theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hν hν' hμμ' hμ'μ hνν' hν'ν
  have h := boundedDerivative_iff_dominated hν
  refine ⟨h, h.trans (Iff.trans ?_ (boundedDerivative_iff_dominated hν').symm)⟩
  exact ⟨fun hdom ↦ dominated_trans hν'ν (dominated_trans hdom (dominated_map hf hμμ')),
    fun hdom ↦ dominated_trans hνν' (dominated_trans hdom (dominated_map hf hμ'μ))⟩
