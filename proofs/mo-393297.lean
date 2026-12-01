import OMAStatements.S_mo_393297

open MeasureTheory Set OMA.S_mo_393297

namespace OMA.TransportPulse

private noncomputable def pulse : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 2, by norm_num, by norm_num⟩

-- adapted from `MO221989.support_bump` in mo-221989.lean
private lemma pulse_support : Function.support (pulse : ℝ → ℝ) = Ioo (0 : ℝ) 1 := by
  rw [ContDiffBump.support_eq, Real.ball_eq_Ioo]
  norm_num [pulse]

private lemma pulse_zero {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : pulse t = 0 := by
  apply Function.notMem_support.mp
  rwa [pulse_support]

private noncomputable def y (t x : ℝ) : ℝ := 2 * pulse (t - x)

private noncomputable def v (t x : ℝ) : ℝ := pulse ((t - 1) + x)

private lemma v_right (t : ℝ) : v t 1 = pulse t := by
  simp [v]

private lemma transport (t x : ℝ) : deriv (fun s => y s x) t + deriv (y t) x = 0 := by
  let f : ℝ → ℝ := fun z => 2 * pulse z
  change deriv (fun s => f (s - x)) t + deriv (fun z => f (t - z)) x = 0
  rw [deriv_comp_sub_const, deriv_comp_const_sub, add_neg_cancel]

private lemma sqrt_integral_double (f : ℝ → ℝ) (a b : ℝ) :
    Real.sqrt (∫ x in a..b, (2 * f x) ^ 2) = 2 * Real.sqrt (∫ x in a..b, (f x) ^ 2) := by
  simp_rw [mul_pow, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg (2 : ℝ)),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma space_double (t : ℝ) : spaceL2 y t = 2 * spaceL2 v t := by
  unfold spaceL2 y v
  rw [sqrt_integral_double]
  have h₁ := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun z => (pulse z) ^ 2) t
  have h₂ := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := 1)
    (fun z => (pulse z) ^ 2) (t - 1)
  rw [sub_zero] at h₁
  rw [add_zero, sub_add_cancel] at h₂
  rw [h₁, h₂]

private lemma time_double : timeLInfSpaceL2 y = 2 * timeLInfSpaceL2 v := by
  have h : spaceL2 y = (2 : ℝ) • spaceL2 v := funext space_double
  unfold timeLInfSpaceL2
  rw [h, eLpNormEssSup_const_smul, ENNReal.toReal_mul]
  simp

private lemma integral_pulse_sq (a b : ℝ) (ha : a ≤ 0) (hb : 1 ≤ b) :
    (∫ t in a..b, (pulse t) ^ 2) = ∫ t : ℝ, (pulse t) ^ 2 := by
  rw [intervalIntegral.integral_of_le (ha.trans (zero_le_one.trans hb))]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp [pulse_zero (fun h => ht ⟨ha.trans_lt h.1, h.2.le.trans hb⟩)]

private lemma boundary_double : boundaryL2 y = 2 * boundaryL2 v := by
  unfold boundaryL2 y
  simp_rw [v_right]
  rw [sqrt_integral_double]
  have h := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := 4)
    (fun z => (pulse z) ^ 2) 1
  rw [h, integral_pulse_sq (0 - 1) (4 - 1) (by norm_num) (by norm_num),
    integral_pulse_sq 0 4 le_rfl (by norm_num)]

private lemma boundary_pos : 0 < boundaryL2 v := by
  unfold boundaryL2
  simp_rw [v_right]
  rw [integral_pulse_sq 0 4 le_rfl (by norm_num)]
  apply Real.sqrt_pos.2
  have hc : Continuous (fun t : ℝ => (pulse t) ^ 2) := pulse.continuous.pow 2
  have hs : HasCompactSupport (fun t : ℝ => (pulse t) ^ 2) := by
    simp_rw [pow_two]
    change HasCompactSupport ((pulse : ℝ → ℝ) * (pulse : ℝ → ℝ))
    exact pulse.hasCompactSupport.mul_right
  have hcenter : pulse (1 / 2) = 1 := pulse.one_of_mem_closedBall (by
    simpa using pulse.rIn_pos.le)
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun _ => sq_nonneg _)
    (by rw [hcenter]; norm_num)

end OMA.TransportPulse

open OMA.TransportPulse in
/-- Reflection in space and translation in time show that the transported pulse doubles both norms. -/
theorem OMA.solution : type_of% @OMA.S_mo_393297.main := by
  refine ⟨y, v, ?_, ?_, fun t _ x _ => transport t x, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (pulse.contDiff.comp (contDiff_fst.sub contDiff_snd))
  · exact pulse.contDiff.comp ((contDiff_fst.sub contDiff_const).add contDiff_snd)
  · intro t _
    simp [y, v_right]
  · intro x hx
    rw [y, pulse_zero (fun h => (not_lt_of_ge (sub_nonpos.mpr hx.1)) h.1), mul_zero]
  · intro M hM
    rw [time_double, boundary_double]
    have ht : 0 ≤ timeLInfSpaceL2 v := ENNReal.toReal_nonneg
    have hb := mul_pos hM boundary_pos
    linarith
