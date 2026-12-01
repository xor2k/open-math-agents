import OMAStatements.S_mo_385446

open MeasureTheory Filter Finset Set
open scoped ProbabilityTheory
open OMA.S_mo_385446

/-- The exponential score is a supermartingale under the conditional moment bound. -/
private theorem likelihood_supermartingale {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {Y : ℕ → Ω → ℝ} {p : ℕ → ℝ}
    (hAdapted : StronglyAdapted ℱ (likelihood Y p))
    (hIntegrable : ∀ n, Integrable (likelihood Y p n) μ)
    (hIncrement : ∀ i, Integrable (fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) μ)
    (hCond : ∀ i, μ[(fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i] ≤ᵐ[μ] 1) :
    Supermartingale (likelihood Y p) ℱ μ := by
  refine supermartingale_nat hAdapted hIntegrable fun i ↦ ?_
  let G : Ω → ℝ := fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)
  have hSplit : likelihood Y p (i + 1) = likelihood Y p i * G := by
    funext ω
    simp only [likelihood, score, precision, sum_range_succ, Pi.mul_apply, G, ← Real.exp_add]
    congr 1
    ring
  have hProduct : Integrable (likelihood Y p i * G) μ := hSplit ▸ hIntegrable (i + 1)
  -- adapted from `ce_Y_G` in proofs/mo-248227.lean
  have hPull := condExp_mul_of_stronglyMeasurable_left (hAdapted i) hProduct (hIncrement i)
  rw [hSplit]
  filter_upwards [hPull, hCond i] with ω hω hBound
  rw [hω, Pi.mul_apply]
  calc
    likelihood Y p i ω * μ[G | ℱ i] ω ≤ likelihood Y p i ω * 1 :=
      mul_le_mul_of_nonneg_left hBound (Real.exp_pos _).le
    _ = likelihood Y p i ω := mul_one _

/-- A crossing of the score boundary forces a crossing of the exponential boundary. -/
theorem OMA.solution : type_of% @OMA.S_mo_385446.main := by
  intro Ω mΩ μ hProbability ℱ Y p hp hAdapted hIntegrable hIncrement hCond m N
  have hSuper := likelihood_supermartingale hAdapted hIntegrable hIncrement hCond
  have hPrecision : Monotone (precision p) := by
    intro j k hjk
    exact sum_le_sum_of_subset_of_nonneg (range_mono hjk) (fun i _ _ ↦ hp i)
  let threshold := Real.exp (precision p m / 8)
  let T : Ω → ℕ∞ := fun ω ↦ (hittingBtwn (likelihood Y p) (Set.Ici threshold) m N ω : ℕ)
  have hStopping : IsStoppingTime ℱ T :=
    hAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hBounded : ∀ ω, T ω ≤ N := fun ω ↦
    WithTop.coe_le_coe.mpr (hittingBtwn_le ω)
  have hHit : {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω} ⊆
      {ω | threshold ≤ stoppedValue (likelihood Y p) T ω} := by
    intro ω hω
    obtain ⟨n, hn, hScore⟩ := hω
    apply stoppedValue_hittingBtwn_mem (s := Set.Ici threshold)
    refine ⟨n, hn, ?_⟩
    change threshold ≤ likelihood Y p n ω
    apply Real.exp_le_exp.mpr
    have hPrec := hPrecision hn.1
    linarith
  have hStopped : (∫ ω, stoppedValue (likelihood Y p) T ω ∂μ) ≤ 1 := by
    -- adapted from `bounded_case` in proofs/mo-180613.lean
    have hOptional := hSuper.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0)
      hStopping (fun _ ↦ bot_le) hBounded
    have hNeg : stoppedValue (-(likelihood Y p)) T = -stoppedValue (likelihood Y p) T := rfl
    rw [stoppedValue_const, hNeg] at hOptional
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hOptional
    have hInit : likelihood Y p 0 = 1 := by
      funext ω
      simp [likelihood, score, precision]
    simpa only [hInit, Pi.one_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
      using hOptional
  have hPositive : 0 < threshold := Real.exp_pos _
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (f := stoppedValue (likelihood Y p) T)
    (ae_of_all μ (fun ω ↦ (Real.exp_pos _).le))
    (integrable_stoppedValue ℕ hStopping hIntegrable hBounded) threshold
  have hMeasure : μ.real {ω | threshold ≤ stoppedValue (likelihood Y p) T ω} ≤
      1 / threshold := by
    rw [le_div_iff₀ hPositive, mul_comm]
    exact hMarkov.trans hStopped
  simpa only [one_div, threshold, Real.exp_neg] using (measureReal_mono hHit).trans hMeasure
