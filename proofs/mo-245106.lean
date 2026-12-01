import OMAStatements.S_mo_245106

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_245106

private lemma radius_one (x : State 1) : radius x = (x 0 : ℝ) := by
  simp [radius]

private noncomputable def advance (x : State 1) : State 1 :=
  fun _ ↦ ⟨(x 0 : ℝ) + 1 / ((x 0 : ℝ) + 1), by positivity⟩

private lemma measurable_advance : Measurable advance := by
  have hx : Continuous (fun x : State 1 ↦ (x 0 : ℝ)) := by fun_prop
  have hden : Continuous (fun x : State 1 ↦ (x 0 : ℝ) + 1) := hx.add continuous_const
  have hreal : Continuous (fun x : State 1 ↦ (x 0 : ℝ) + 1 / ((x 0 : ℝ) + 1)) :=
    hx.add (continuous_const.div hden (fun x ↦ by positivity))
  exact measurable_pi_iff.2 fun _ ↦ (hreal.subtype_mk _).measurable

private lemma advance_sub (x : State 1) :
    (advance x 0 : ℝ) - (x 0 : ℝ) = 1 / ((x 0 : ℝ) + 1) := by
  change (x 0 : ℝ) + 1 / ((x 0 : ℝ) + 1) - (x 0 : ℝ) = _
  ring

private lemma advance_increases_radius (x : State 1) : radius x ≤ radius (advance x) := by
  rw [radius_one, radius_one, ← sub_nonneg, advance_sub]
  positivity

private lemma stepDist_advance_le_one (x : State 1) : stepDist x (advance x) ≤ 1 := by
  rw [stepDist, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, advance_sub, abs_of_nonneg (by positivity)]
  simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (le_add_of_nonneg_left (x 0).property)

private noncomputable def advanceKernel : Kernel (State 1) (State 1) :=
  Kernel.deterministic advance measurable_advance

private lemma advanceKernel_drift (x : State 1) :
    drift advanceKernel x = 1 / ((x 0 : ℝ) + 1) := by
  rw [drift, advanceKernel, Kernel.integral_deterministic, radius_one, radius_one, advance_sub]

private lemma measurable_ofReal_radius_one :
    Measurable (fun x : State 1 ↦ ENNReal.ofReal (radius x)) := by
  simp_rw [radius_one]
  fun_prop

private noncomputable def initialPoint (n : ℕ) : State 1 := fun _ ↦ (2 : ℝ≥0) ^ (n + 1)

private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def initialLaw : Measure (State 1) :=
  (geometricMeasure half).map initialPoint

private lemma initialLaw_probability : IsProbabilityMeasure initialLaw :=
  Measure.isProbabilityMeasure_map (Measurable.of_discrete (f := initialPoint)).aemeasurable

-- The constant contributions to the integral give an infinite sum,
-- adapted from `infinite_open` in proofs/mo-243037.lean.
private lemma initialLaw_mean : meanRadius initialLaw = ⊤ := by
  have hhalf : half ≠ 0 := by
    intro h
    have hreal := congrArg Subtype.val h
    norm_num [half] at hreal
  unfold meanRadius initialLaw
  rw [lintegral_map measurable_ofReal_radius_one Measurable.of_discrete,
    geometricMeasure_eq hhalf, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, radius_one]
  have hterm (n : ℕ) :
      ENNReal.ofReal ((1 - (half : ℝ)) ^ n * (half : ℝ)) *
        ENNReal.ofReal (initialPoint n 0 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (geometricMeasure_nonneg half n)]
    have hprob : (half : ℝ) = (2 : ℝ)⁻¹ := by norm_num [half]
    have hfail : 1 - (half : ℝ) = (2 : ℝ)⁻¹ := by norm_num [half]
    have hpoint : (initialPoint n 0 : ℝ) = (2 : ℝ) ^ (n + 1) := by
      simp [initialPoint]
    rw [hfail, hprob, ← pow_succ, hpoint, inv_pow, inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

private lemma lawAt_mean (n : ℕ) : meanRadius (lawAt advanceKernel initialLaw n) = ⊤ := by
  induction n with
  | zero => exact initialLaw_mean
  | succ n ih =>
    apply top_unique
    rw [← ih, meanRadius, lawAt, meanRadius,
      Measure.lintegral_bind advanceKernel.measurable.aemeasurable
        measurable_ofReal_radius_one.aemeasurable]
    simp_rw [advanceKernel, Kernel.lintegral_deterministic]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (advance_increases_radius x)

end OMA.S_mo_245106

open OMA.S_mo_245106

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245106.main) := by
  intro h
  have hlim := h 1 advanceKernel initialLaw
    (Kernel.isMarkovKernel_deterministic measurable_advance) initialLaw_probability
    (fun x ↦ ⟨{advance x}, by
      rw [advanceKernel, Kernel.deterministic_apply, Finset.coe_singleton]
      exact Measure.dirac_apply_of_mem (Set.mem_singleton _)⟩) ?_ ?_ ?_
  · obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) 1 zero_lt_one).exists
    rw [lawAt_mean, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)] at hn
    exact (not_le_of_gt ENNReal.one_lt_top) hn
  · refine ⟨1, fun n ↦ Eventually.of_forall fun x ↦ ?_⟩
    rw [advanceKernel, Kernel.deterministic_apply, ae_dirac_eq]
    simpa only [Filter.eventually_pure] using stepDist_advance_le_one x
  · intro x
    rw [advanceKernel_drift]
    positivity
  · intro ε hε
    refine ⟨1 / ε, fun x hx ↦ ?_⟩
    rw [advanceKernel_drift]
    rw [radius_one] at hx
    exact (one_div_le (by positivity) hε).2 (hx.trans (by linarith))
