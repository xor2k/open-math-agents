import OMAStatements.S_mo_273844

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_273844

private theorem approximation_bound {Ω : Type} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω}
    (X : Ω → ℝ) {ε : ℝ} (hm : m ≤ m₀) (hX : Integrable X μ)
    (hε : 0 < ε) :
    μ.real {x | ε < ‖(μ[X | m]) x - X x‖} ≤ 2 * @approximationError Ω m₀ μ m X / ε := by
  let D : Ω → ℝ := μ[X | m] - X
  let A : Set Ω := {x | ε < ‖D x‖}
  change μ.real A ≤ _
  have hD : Integrable D μ := integrable_condExp.sub hX
  have hsubset : A ⊆ {x | ε ≤ ‖D x‖} := by
    intro x hx
    change ε ≤ ‖D x‖
    exact (show ε < ‖D x‖ from hx).le
  have hMarkov : ε * μ.real A ≤ ∫ x, ‖D x‖ ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsubset) hε.le).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => norm_nonneg (D x)) hD.norm ε)
  suffices ε * μ.real A / 2 ≤ @approximationError Ω m₀ μ m X by
    apply (le_div_iff₀ hε).2
    linarith
  apply le_csInf
  · exact ⟨∫ x, ‖X x - 0‖ ∂μ, fun _ => 0, stronglyMeasurable_const, integrable_const 0, rfl⟩
  rintro d ⟨g, hgm, hg, rfl⟩
  have hsub : μ[X - g | m] =ᵐ[μ] μ[X | m] - g := by
    simpa only [condExp_of_stronglyMeasurable hm hgm hg] using condExp_sub hX hg m
  have hbound : ∀ᵐ x ∂μ, ‖D x‖ ≤ ‖(μ[X - g | m]) x‖ + ‖X x - g x‖ := by
    filter_upwards [hsub] with x hx
    rw [hx, Pi.sub_apply]
    have h : D x = ((μ[X | m]) x - g x) - (X x - g x) := by
      change (μ[X | m]) x - X x = _
      ring
    rw [h]
    exact norm_sub_le _ _
  have hint : (∫ x, ‖D x‖ ∂μ) ≤ 2 * ∫ x, ‖X x - g x‖ ∂μ := by
    calc
      (∫ x, ‖D x‖ ∂μ) ≤ ∫ x, (‖(μ[X - g | m]) x‖ + ‖X x - g x‖) ∂μ :=
        integral_mono_ae hD.norm (integrable_condExp.norm.add (hX.sub hg).norm) hbound
      _ = (∫ x, ‖(μ[X - g | m]) x‖ ∂μ) + ∫ x, ‖X x - g x‖ ∂μ :=
        integral_add integrable_condExp.norm (hX.sub hg).norm
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add_left (integral_norm_condExp_le (m := m) (μ := μ) (X - g)) _
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa [mul_comm] using hMarkov.trans hint)

private theorem measurable_observation (q : ℝ) : Measurable (observation q) :=
  measurable_const.ite (measurableSet_le measurable_id.abs measurable_const) measurable_id

private theorem information_le (q : ℝ) : information q ≤ (inferInstance : MeasurableSpace ℝ) :=
  (measurable_observation q).comap_le

private theorem observation_comp {p q : ℝ} (hqp : q ≤ p) :
    observation p ∘ observation q = observation p := by
  funext x
  by_cases hx : |x| ≤ q
  · simp [observation, stopped, hx, hx.trans hqp]
  · simp [observation, stopped, hx]

private theorem information_exhausts (q : ℕ → ℝ) (hq : Antitone q) (hlim : Tendsto q atTop (𝓝 0)) :
    Monotone (fun n ↦ information (q n)) ∧
      (⨆ n, information (q n)) = (inferInstance : MeasurableSpace ℝ) := by
  constructor
  · intro i j hij
    exact MeasurableSpace.comap_le_comap_of_eq_comp (observation (q i))
      (measurable_observation (q i)) (observation_comp (hq hij)).symm
  · apply le_antisymm (iSup_le fun n => information_le (q n))
    have hid : Measurable[⨆ n, information (q n)] (id : ℝ → ℝ) := by
      refine @measurable_of_tendsto_metrizable ℝ ℝ (⨆ n, information (q n)) _ _ _ _
        (fun n => observation (q n)) id (fun n => Measurable.iSup' n (comap_measurable _)) ?_
      rw [tendsto_pi_nhds]
      intro x
      by_cases hx : x = 0
      · subst x
        simp [observation, stopped]
      · apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (gt_mem_nhds (abs_pos.mpr hx))] with n hn
        simp [observation, stopped, not_le.mpr hn]
    simpa using hid.comap_le

private def central (q : ℝ) : Set ℝ := {x | |x| ≤ q}

private theorem measurable_central (q : ℝ) : MeasurableSet (central q) :=
  measurableSet_le measurable_id.abs measurable_const

private theorem central_eq_Icc (q : ℝ) : central q = Icc (-q) q := by
  ext x
  change |x| ≤ q ↔ -q ≤ x ∧ x ≤ q
  exact abs_le

private theorem central_mono : Monotone central := fun _ _ hab _ hx => le_trans hx hab

private theorem uniform_isProbability : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem uniform_real_central {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    uniform.real (central q) = q := by
  have hsub : central q ⊆ Icc (-1 : ℝ) 1 := by
    rw [central_eq_Icc]
    exact Icc_subset_Icc (neg_le_neg hq1) hq1
  rw [measureReal_def, uniform, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_central q), inter_eq_left.mpr hsub, central_eq_Icc,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (by linarith : -q ≤ q))]
  norm_num
  ring

private theorem preimage_neg_central (q : ℝ) : (Neg.neg : ℝ → ℝ) ⁻¹' central q = central q := by
  ext x
  simp [central, abs_neg]

private theorem neg_preserves_uniform : MeasurePreserving (Neg.neg : ℝ → ℝ) uniform uniform := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (measurable_central 1)
  rw [preimage_neg_central, central_eq_Icc] at h
  refine ⟨h.measurable, ?_⟩
  rw [uniform, Measure.map_smul, h.map_eq]

private theorem integral_central_eq_zero {Y : ℝ → ℝ} (hodd : ∀ x, Y (-x) = -Y x) (q : ℝ) :
    (∫ x in central q, Y x ∂uniform) = 0 := by
  have h := neg_preserves_uniform.restrict_preimage (measurable_central q)
  rw [preimage_neg_central] at h
  have heq := h.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding Y
  simp_rw [hodd, integral_neg] at heq
  linarith

-- The truncation construction is from Michael's answer at https://math.stackexchange.com/a/2295045.
private theorem condExp_stopped [IsProbabilityMeasure uniform] {Y : ℝ → ℝ} (q : ℝ)
    (hY : Measurable Y) (hYi : Integrable Y uniform) (hodd : ∀ x, Y (-x) = -Y x) :
    (uniform[Y | information q]) =ᵐ[uniform] stopped q Y := by
  classical
  have hY0 : Y 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  have hcomp : stopped q Y = Y ∘ observation q := by
    funext x
    by_cases hx : |x| ≤ q <;> simp [stopped, observation, hx, hY0]
  have hmeas : Measurable[information q] (stopped q Y) := by
    rw [hcomp]
    exact hY.comp (comap_measurable (observation q))
  have hint : Integrable (stopped q Y) uniform := by
    refine hYi.mono (hmeas.mono (information_le q) le_rfl).aestronglyMeasurable (ae_of_all _ ?_)
    intro x
    by_cases hx : |x| ≤ q <;> simp [stopped, hx]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (information_le q) hYi
    (fun s _ _ => hint.integrableOn) ?_ hmeas.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hdiff : (fun x => Y x - stopped q Y x) = (central q).indicator Y := by
    funext x
    by_cases hx : |x| ≤ q <;> simp [stopped, central, hx]
  have hinter : central q ∩ observation q ⁻¹' t = if 0 ∈ t then central q else ∅ := by
    ext x
    by_cases hx : |x| ≤ q <;> by_cases ht0 : (0 : ℝ) ∈ t <;>
      simp [central, observation, stopped, hx, ht0]
  symm
  rw [← sub_eq_zero, ← integral_sub hYi.integrableOn hint.integrableOn, hdiff,
    integral_indicator (measurable_central q), Measure.restrict_restrict (measurable_central q), hinter]
  split_ifs
  · exact integral_central_eq_zero hodd q
  · simp

private theorem measurable_signPayoff : Measurable signPayoff :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private theorem signPayoff_odd (x : ℝ) : signPayoff (-x) = -signPayoff x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signPayoff, hx, hx.not_gt]
  · simp [signPayoff]
  · simp [signPayoff, hx, hx.not_gt]

private theorem norm_signPayoff_of_ne_zero {x : ℝ} (hx : x ≠ 0) : ‖signPayoff x‖ = 1 := by
  rcases lt_or_gt_of_ne hx with h | h <;> simp [signPayoff, h, h.not_gt]

private theorem integrable_signPayoff [IsProbabilityMeasure uniform] : Integrable signPayoff uniform := by
  refine Integrable.of_bound measurable_signPayoff.aestronglyMeasurable 1 (ae_of_all _ ?_)
  intro x
  by_cases hx : x = 0
  · simp [hx, signPayoff]
  · rw [norm_signPayoff_of_ne_zero hx]

private theorem integrable_id_uniform : Integrable (id : ℝ → ℝ) uniform := by
  have h : IntegrableOn (id : ℝ → ℝ) (Icc (-1) 1) volume := continuous_id.integrableOn_Icc
  exact h.smul_measure (by simp)

private theorem tail_measure_congr {f g Y : ℝ → ℝ} (h : f =ᵐ[uniform] g) (ε : ℝ) :
    uniform.real {x | ε < ‖f x - Y x‖} = uniform.real {x | ε < ‖g x - Y x‖} := by
  apply measureReal_congr
  filter_upwards [h] with x hx
  change (ε < ‖f x - Y x‖) = (ε < ‖g x - Y x‖)
  rw [hx]

private theorem signPayoff_tail [IsProbabilityMeasure uniform] {q ε : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) :
    uniform.real {x | ε < ‖stopped q signPayoff x - signPayoff x‖} = q := by
  have hevent : {x | ε < ‖stopped q signPayoff x - signPayoff x‖} = central q \ {0} := by
    ext x
    by_cases hx : |x| ≤ q
    · by_cases hx0 : x = 0
      · simp [hx0, stopped, signPayoff, hε.not_gt]
      · have hnorm : |signPayoff x| = 1 := by
          simpa only [Real.norm_eq_abs] using norm_signPayoff_of_ne_zero hx0
        simp [stopped, central, hx, hx0, hnorm, hε1]
    · simp [stopped, central, hx, hε.not_gt]
  have hzero : uniform.real ({0} : Set ℝ) = 0 := by
    simp [measureReal_def, uniform, Measure.smul_apply]
  rw [hevent, measureReal_sdiff_null hzero, uniform_real_central hq hq1]

private theorem id_tail [IsProbabilityMeasure uniform] {q ε : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε) :
    uniform.real {x | ε < ‖observation q x - x‖} = max (q - ε) 0 := by
  have hevent : {x | ε < ‖observation q x - x‖} = central q \ central ε := by
    ext x
    by_cases hx : |x| ≤ q
    · simp [observation, stopped, central, hx, Real.norm_eq_abs]
    · simp [observation, stopped, central, hx, hε.not_gt]
  rw [hevent]
  by_cases h : ε ≤ q
  · rw [measureReal_sdiff (central_mono h) (measurable_central ε), uniform_real_central hq hq1,
      uniform_real_central hε.le (h.trans hq1), max_eq_left (sub_nonneg.mpr h)]
  · have h' : q ≤ ε := (lt_of_not_ge h).le
    rw [sdiff_eq_empty.mpr (central_mono h'), measureReal_empty, max_eq_right (sub_nonpos.mpr h')]

theorem OMA.solution : type_of% @OMA.S_mo_273844.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω m₀ μ hμ m X ε hm hX hε
    exact @approximation_bound Ω m₀ μ hμ m X ε hm hX hε
  · exact uniform_isProbability
  · intro q hq hq1
    let _ : IsProbabilityMeasure uniform := uniform_isProbability
    have hs := condExp_stopped q measurable_signPayoff integrable_signPayoff signPayoff_odd
    have hi : (uniform[(id : ℝ → ℝ) | information q]) =ᵐ[uniform] observation q :=
      condExp_stopped q measurable_id integrable_id_uniform (fun _ => rfl)
    refine ⟨hs, hi, ?_, ?_⟩
    · intro ε hε hε1
      exact (tail_measure_congr hs ε).trans (signPayoff_tail hq hq1 hε hε1)
    · intro ε hε
      exact (tail_measure_congr hi ε).trans (id_tail hq hq1 hε)
  · intro q hq _ hlim
    exact information_exhausts q hq hlim
