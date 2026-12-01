import OMAStatements.S_mo_467110

open Asymptotics Topology

private noncomputable def absFlow (t x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp t * x else Real.exp (-t) * x

private theorem absFlow_hasDerivAt_time (t x : ℝ) :
    HasDerivAt (fun s => absFlow s x) |absFlow t x| t := by
  by_cases hx : 0 ≤ x
  · simp only [absFlow, if_pos hx, abs_of_nonneg (mul_nonneg (Real.exp_pos t).le hx)]
    exact (Real.hasDerivAt_exp t).mul_const x
  · simp only [absFlow, if_neg hx,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-t)).le (le_of_not_ge hx))]
    simpa [neg_mul] using (((hasDerivAt_neg' (x := t)).exp).mul_const x)

private theorem absFlow_integral (t x : ℝ) :
    absFlow t x = x + ∫ s in (0 : ℝ)..t, |absFlow s x| := by
  have hcont : Continuous fun s => absFlow s x :=
    continuous_iff_continuousAt.mpr fun s => (absFlow_hasDerivAt_time s x).continuousAt
  have hinit : absFlow 0 x = x := by simp [absFlow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => absFlow_hasDerivAt_time s x) (hcont.abs.intervalIntegrable _ _), hinit]
  ring

private theorem absFlow_not_differentiableAt (t : ℝ) (ht : 0 < t) :
    ¬ DifferentiableAt ℝ (absFlow t) 0 := by
  intro h
  have linearDeriv (a : ℝ) : HasDerivAt (fun x => a * x) a 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (x := (0 : ℝ))).const_mul a
  have rightDeriv : HasDerivWithinAt (absFlow t) (Real.exp t) (Set.Ici 0) 0 :=
    (linearDeriv (Real.exp t)).hasDerivWithinAt.congr_of_mem
      (fun x hx => if_pos hx) Set.self_mem_Ici
  have leftDeriv : HasDerivWithinAt (absFlow t) (Real.exp (-t)) (Set.Iic 0) 0 := by
    refine (linearDeriv (Real.exp (-t))).hasDerivWithinAt.congr_of_mem ?_ Set.self_mem_Iic
    intro x hx
    have hx' : x ≤ 0 := hx
    rcases hx'.lt_or_eq with hx | rfl
    · exact if_neg (not_le_of_gt hx)
    · simp [absFlow]
  have right := uniqueDiffWithinAt_Ici (0 : ℝ)
  have left := uniqueDiffWithinAt_Iic (0 : ℝ)
  have hr := rightDeriv.derivWithin right
  have hl := leftDeriv.derivWithin left
  rw [h.hasDerivAt.hasDerivWithinAt.derivWithin right] at hr
  rw [h.hasDerivAt.hasDerivWithinAt.derivWithin left] at hl
  exact (Real.exp_lt_exp.mpr (neg_lt_self ht)).ne (hl.symm.trans hr)

theorem OMA.solution : type_of% @OMA.S_mo_467110.main := by
  refine ⟨abs, absFlow, ?_, absFlow_integral, absFlow_not_differentiableAt, ?_⟩
  · apply LipschitzWith.mk_one
    intro x y
    simpa [Real.dist_eq] using abs_abs_sub_abs_le x y
  · rintro t ht ⟨d, hd⟩
    have hderiv : HasDerivAt (absFlow t) d 0 :=
      hasDerivAt_iff_isLittleO.mpr (by simpa only [smul_eq_mul] using hd)
    exact absFlow_not_differentiableAt t ht hderiv.differentiableAt
