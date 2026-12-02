import OMAStatements.S_mo_223511

open MeasureTheory ProbabilityTheory Real Set OMA.S_mo_223511
open scoped ENNReal NNReal

private theorem gaussian_tilt (u z : ℝ) :
    gaussianPDFReal 0 1 z * tilt u z = gaussianPDFReal u 1 z := by
  simp only [gaussianPDFReal_def, tilt, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
    ← exp_add]
  rw [show -(z ^ 2) / 2 + (u * z - u ^ 2 / 2) = -((z - u) ^ 2) / 2 by ring]

private theorem exp_mul_gaussian (u z : ℝ) :
    exp (u * z) * gaussianPDFReal 0 1 z = exp (u ^ 2 / 2) * gaussianPDFReal u 1 z := by
  calc
    exp (u * z) * gaussianPDFReal 0 1 z =
        (exp (u ^ 2 / 2) * exp (u * z - u ^ 2 / 2)) * gaussianPDFReal 0 1 z := by
          rw [← exp_add, show u ^ 2 / 2 + (u * z - u ^ 2 / 2) = u * z by ring]
    _ = exp (u ^ 2 / 2) * gaussianPDFReal u 1 z := by
      rw [← gaussian_tilt u z, tilt, mul_assoc, mul_comm (exp (u * z - u ^ 2 / 2))]

private theorem tilted_tail (u a : ℝ) :
    (∫ z in Ioi a, exp (u * z) * gaussianPDFReal 0 1 z) =
      exp (u ^ 2 / 2) * normalTail (a - u) := by
  simp_rw [exp_mul_gaussian, integral_const_mul]
  unfold normalTail
  congr 1
  have hpreimage : (fun z : ℝ => z - u) ⁻¹' Ioi (a - u) = Ioi a := by
    ext z
    simp
  have h := (measurePreserving_sub_right (volume : Measure ℝ) u).setIntegral_preimage_emb
    (MeasurableEquiv.subRight u).measurableEmbedding (gaussianPDFReal 0 1) (Ioi (a - u))
  rw [hpreimage] at h
  simpa only [gaussianPDFReal_sub, zero_add] using h

theorem OMA.solution : type_of% @OMA.S_mo_223511.main := by
  refine ⟨gaussian_tilt, ?_, tilted_tail, ?_⟩
  · intro Ω _ μ _ u hu
    simp_rw [gaussian_tilt]
    have hmeas : Measurable (fun z : Ω × ℝ =>
        ENNReal.ofReal (gaussianPDFReal (u z.1) 1 z.2)) :=
      ENNReal.measurable_ofReal.comp (measurable_uncurry_gaussianPDFReal.comp
        ((hu.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
    rw [lintegral_prod _ hmeas.aemeasurable]
    simp [lintegral_gaussianPDFReal_eq_one _ one_ne_zero]
  · intro s strike rateTime w hs hstrike hw base cut
    have hbase : 0 < base := mul_pos hs (exp_pos _)
    have hcut (z : ℝ) : cut < z ↔ strike < base * exp (w * z) := by
      change log (strike / base) / w < z ↔ _
      rw [div_lt_iff₀ hw, mul_comm z w, log_lt_iff_lt_exp (div_pos hstrike hbase),
        div_lt_iff₀ hbase, mul_comm (exp (w * z)) base]
    have hpayoff :
        (fun z : ℝ => max 0 (s * exp (rateTime - w ^ 2 / 2 + w * z) - strike) *
          gaussianPDFReal 0 1 z) =
        (Ioi cut).indicator (fun z => (base * exp (w * z) - strike) * gaussianPDFReal 0 1 z) := by
      funext z
      have hprice : s * exp (rateTime - w ^ 2 / 2 + w * z) = base * exp (w * z) := by
        dsimp [base]
        rw [exp_add, mul_assoc]
      rw [hprice]
      by_cases hz : z ∈ Ioi cut
      · rw [indicator_of_mem hz, max_eq_right (sub_nonneg.mpr ((hcut z).mp hz).le)]
      · have hle : base * exp (w * z) ≤ strike := le_of_not_gt (fun h => hz ((hcut z).mpr h))
        rw [indicator_of_notMem hz, max_eq_left (sub_nonpos.mpr hle), zero_mul]
    rw [hpayoff, integral_indicator measurableSet_Ioi]
    simp_rw [sub_mul, mul_assoc base]
    have hmoment : Integrable (fun z => exp (w * z) * gaussianPDFReal 0 1 z) := by
      simp_rw [exp_mul_gaussian]
      exact (integrable_gaussianPDFReal w 1).const_mul _
    rw [integral_sub (hmoment.const_mul base).restrict
      ((integrable_gaussianPDFReal 0 1).const_mul strike).restrict]
    rw [integral_const_mul, integral_const_mul, tilted_tail]
    change exp (-rateTime) * (base * (exp (w ^ 2 / 2) * normalTail (cut - w)) -
      strike * normalTail cut) = _
    have hdiscount : exp (-rateTime) * (base * exp (w ^ 2 / 2)) = s := by
      dsimp [base]
      rw [mul_assoc s, ← exp_add, sub_add_cancel, mul_left_comm (exp (-rateTime)) s,
        ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [mul_sub, ← mul_assoc base, ← mul_assoc (exp (-rateTime)), hdiscount]
    ring
