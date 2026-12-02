import OMAStatements.S_arxiv_2509_17590

open MeasureTheory Set Filter Topology

/-- Integrating the Gaussian tail with weight `2 * (u + a)` evaluates at the lower endpoint. -/
private theorem shifted_gaussian_lintegral {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal
      (2 * (u + a) * Real.exp (-((u + a) ^ 2 / (2 * v)))) =
        ENNReal.ofReal (2 * v * Real.exp (-(a ^ 2 / (2 * v)))) := by
  let G : ℝ → ℝ := fun u => -(2 * v) * Real.exp (-((u + a) ^ 2 / (2 * v)))
  let g : ℝ → ℝ := fun u => 2 * (u + a) * Real.exp (-((u + a) ^ 2 / (2 * v)))
  have hderiv (u : ℝ) (_ : u ∈ Ici 0) : HasDerivAt G (g u) u := by
    have hd := ((((hasDerivAt_id u).add_const a).pow 2).div_const (2 * v)).neg.exp
    convert hd.const_mul (-(2 * v)) using 1 <;> try rfl
    simp [g]
    field_simp
  have hg_nonneg (u : ℝ) (hu : u ∈ Ioi 0) : 0 ≤ g u := by
    have hu_pos : 0 < u := mem_Ioi.mp hu
    dsimp [g]
    positivity
  have hshift : Tendsto (fun u : ℝ => u + a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_id
  have hdiv : Tendsto (fun u : ℝ => (u + a) ^ 2 / (2 * v)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hshift).atTop_div_const
      (mul_pos two_pos hv)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
    simpa [G, Function.comp_def] using hexp.const_mul (-(2 * v))
  change (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u)) = _
  have hg_integrable := integrableOn_Ioi_deriv_of_nonneg' hderiv hg_nonneg hlim
  have hg_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact hg_nonneg u hu
  rw [← ofReal_integral_eq_lintegral_ofReal hg_integrable hg_ae,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg_nonneg hlim]
  simp [G]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ hmgf a ha
  let v := σ ^ 2
  have hv : 0 < v := hσ
  have htail (t : ℝ) (ht : 0 < t) :
      P {ω | t ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := by
    let l := t / v
    have hl : 0 < l := div_pos ht hv
    let F := fun ω => ENNReal.ofReal (Real.exp (l * X ω))
    have hF : Measurable F := by
      dsimp [F]
      fun_prop
    have hsubset : {ω | t ≤ X ω} ⊆ {ω | ENNReal.ofReal (Real.exp (l * t)) ≤ F ω} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (show t ≤ X ω from hω) hl.le))
    -- adapted from `chafaiRescaled_measure_Ioi_le` in mo-360993.R1.H1.lean
    calc
      P {ω | t ≤ X ω} ≤ P {ω | ENNReal.ofReal (Real.exp (l * t)) ≤ F ω} :=
        measure_mono hsubset
      _ ≤ (∫⁻ ω, F ω ∂P) / ENNReal.ofReal (Real.exp (l * t)) :=
        meas_ge_le_lintegral_div hF.aemeasurable
          (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (l ^ 2 * v / 2)) /
          ENNReal.ofReal (Real.exp (l * t)) :=
        ENNReal.div_le_div_right (hmgf l hl) _
      _ = ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2
        dsimp [l]
        field_simp
        ring
  -- The second moment of the overshoot is its tail integral with weight `2 * u`.
  let Y := fun ω => max (X ω - a) 0
  have hY : Measurable Y := by
    dsimp [Y]
    fun_prop
  have hY_nonneg : 0 ≤ᵐ[P] Y := ae_of_all P (fun _ => le_max_right _ _)
  have hweight_int (u : ℝ) (_ : 0 < u) :
      IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 u :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * t)).intervalIntegrable _ _
  have hweight_nonneg : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ 2 * u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg two_pos.le (mem_Ioi.mp hu).le
  have hweight_sq (y : ℝ) : (∫ u in (0 : ℝ)..y, 2 * u) = y ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P hY_nonneg hY.aemeasurable
    hweight_int hweight_nonneg
  simp_rw [hweight_sq] at hlayer
  change (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) ≤ _
  rw [hlayer]
  calc
    _ ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal
        (2 * (u + a) * Real.exp (-((u + a) ^ 2 / (2 * v)))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have ht : 0 < u + a := add_pos hu_pos ha
      have hset : {ω | u ≤ Y ω} = {ω | u + a ≤ X ω} := by
        ext ω
        simp [Y, not_le.mpr hu_pos, le_sub_iff_add_le]
      rw [hset, ENNReal.ofReal_mul (mul_nonneg two_pos.le ht.le), mul_comm]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (htail (u + a) ht)
    _ = _ := shifted_gaussian_lintegral hv ha
