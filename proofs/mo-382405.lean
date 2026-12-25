import OMAStatements.S_mo_382405

open MeasureTheory OMA.S_mo_382405

namespace OMA.P382405

theorem box (P Q : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    (∫ z in Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1), dv P Q z) =
      ((∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0)) +
      ((∫ y in (0 : ℝ)..1, P (1, y)) - ∫ y in (0 : ℝ)..1, P (0, y)) := by
  have dP := hP.differentiable (by norm_num)
  have dQ := hQ.differentiable (by norm_num)
  have cP := hP.continuous_fderiv (by norm_num)
  have cQ := hQ.continuous_fderiv (by norm_num)
  have hint : IntegrableOn (fun x => fderiv ℝ P x (1, 0) + fderiv ℝ Q x (0, 1))
      (Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((cP.clm_apply continuous_const).add (cQ.clm_apply continuous_const)).continuousOn
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q
    (fun x => fderiv ℝ P x) (fun x => fderiv ℝ Q x)
    ((0 : ℝ), (0 : ℝ)) (1, 1) ⟨zero_le_one, zero_le_one⟩
    hP.continuous.continuousOn hQ.continuous.continuousOn
    (fun x _ => (dP x).hasFDerivAt) (fun x _ => (dQ x).hasFDerivAt) hint
  simp only [dv]
  rw [key]
  ring

theorem deriv_inv (P : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P) (s : ℝ)
    (hg : ∀ z, P (glide z) = s * P z) (z : ℝ × ℝ) :
    fderiv ℝ P (glide z) (1, 0) = s * fderiv ℝ P z (1, 0) ∧
    fderiv ℝ P (glide z) (0, 1) = - (s * fderiv ℝ P z (0, 1)) := by
  have dP := hP.differentiable (by norm_num)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hgl : HasFDerivAt glide L z := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1 + 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst.add_const 1
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => 1 - w.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      hasFDerivAt_snd.const_sub 1
    exact h1.prodMk h2
  have h1 : HasFDerivAt (fun w => P (glide w)) ((fderiv ℝ P (glide z)).comp L) z :=
    (dP (glide z)).hasFDerivAt.comp z hgl
  have h2 : (fun w => P (glide w)) = fun w => s * P w := funext hg
  rw [h2] at h1
  have h3 : HasFDerivAt (fun w => s * P w) (s • fderiv ℝ P z) z :=
    (dP z).hasFDerivAt.const_mul s
  have h4 := h1.unique h3
  have e1 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (1, 0)) h4
  have e2 := congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T (0, 1)) h4
  simp [L] at e1 e2
  constructor
  · simpa using e1
  · have : fderiv ℝ P (glide z) (0, -1) = - fderiv ℝ P (glide z) (0, 1) := by
      rw [show ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) by simp, map_neg]
    rw [this] at e2
    linarith

end OMA.P382405

open OMA.P382405 in
theorem OMA.solution : type_of% @OMA.S_mo_382405.main := by
  refine ⟨?_, ?_⟩
  · intro P Q hP hQ hPg hQg
    have cQ := hQ.continuous
    have flux : ((∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0)) =
        - ∫ x in (0 : ℝ)..2, Q (x, 0) := by
      have e1 : (fun x : ℝ => Q (x, 1)) = fun x => - Q (x + 1, 0) := by
        funext x
        have := hQg (x, 1)
        simp only [glide, sub_self] at this
        linarith
      rw [e1, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_add_right (fun u => Q (u, 0))]
      have i1 : IntervalIntegrable (fun u => Q (u, 0)) volume 0 1 :=
        (cQ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun u => Q (u, 0)) volume 1 2 :=
        (cQ.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have := intervalIntegral.integral_add_adjacent_intervals i1 i2
      norm_num at this ⊢
      linarith
    have stokes : (∫ z in Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1), dv P Q z) =
        (∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0) := by
      rw [box P Q hP hQ]
      have e2 : (fun y : ℝ => P (1, y)) = fun y => P (0, 1 - y) := by
        funext y
        have := hPg (0, 1 - y)
        simp only [glide, zero_add, sub_sub_cancel] at this
        exact this
      rw [e2, intervalIntegral.integral_comp_sub_left (fun y => P (0, y))]
      norm_num
    refine ⟨?_, stokes, flux, ?_⟩
    · intro z
      have a := deriv_inv P hP 1 (fun w => by rw [hPg, one_mul]) z
      have b := deriv_inv Q hQ (-1) (fun w => by rw [hQg]; ring) z
      simp only [dv]
      rw [a.1, b.2]
      ring
    · intro hper
      rw [stokes]
      have e3 : (fun x : ℝ => Q (x, 1)) = fun x => Q (x, 0) := by
        funext x
        have := hper (x, 0)
        simpa using this
      rw [e3, sub_self]
  · refine ⟨fun z => Real.cos (Real.pi * z.1), fun _ => 0, ?_, contDiff_const, ?_, ?_, ?_, ?_⟩
    · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
    · intro z
      simp only [glide]
      rw [show Real.pi * (z.1 + 1) = Real.pi * z.1 + Real.pi by ring, Real.cos_add_pi]
    · intro z
      simp
    · simp
    · have hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => Real.cos (Real.pi * z.1)) :=
        Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
      rw [box (fun z : ℝ × ℝ => Real.cos (Real.pi * z.1)) (fun _ => (0 : ℝ)) hc contDiff_const]
      simp only [mul_one, mul_zero, Real.cos_pi, Real.cos_zero, intervalIntegral.integral_const,
        intervalIntegral.integral_zero]
      norm_num
