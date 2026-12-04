import OMAStatements.S_mo_279575
open OMA.S_mo_279575
open Set

lemma mo279575_strictConvexOn_logGamma :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ Real.Gamma) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  have hz : 0 < a * x + b * y := add_pos (mul_pos ha hx) (mul_pos hb hy)
  have hshift (t : ℝ) (ht : 0 < t) :
      Real.log (Real.Gamma (t + 1)) = Real.log t + Real.log (Real.Gamma t) := by
    rw [Real.Gamma_add_one (ne_of_gt ht),
      Real.log_mul (ne_of_gt ht) (ne_of_gt (Real.Gamma_pos_of_pos ht))]
  have hconv := Real.convexOn_log_Gamma.2
    (show x + 1 ∈ Ioi (0 : ℝ) from by change 0 < x + 1; linarith)
    (show y + 1 ∈ Ioi (0 : ℝ) from by change 0 < y + 1; linarith)
    ha.le hb.le hab
  have hconc := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  simp only [Function.comp_apply, smul_eq_mul] at hconv hconc ⊢
  have harg : a * (x + 1) + b * (y + 1) = a * x + b * y + 1 := by
    calc
      _ = a * x + b * y + (a + b) := by ring
      _ = _ := by rw [hab]
  rw [harg, hshift _ hz, hshift _ hx, hshift _ hy] at hconv
  linarith

lemma mo279575_differentiableAt_Gamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x := by
  apply Real.differentiableAt_Gamma
  intro m
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  exact ne_of_gt (by linarith)

lemma mo279575_hasDerivAt_logGamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.log ∘ Real.Gamma) (digamma x) x := by
  have h := (Real.hasDerivAt_log (ne_of_gt (Real.Gamma_pos_of_pos hx))).comp x
    (mo279575_differentiableAt_Gamma hx).hasDerivAt
  simpa only [digamma, logDeriv_apply, div_eq_mul_inv, mul_comm] using h

theorem OMA.solution : type_of% @OMA.S_mo_279575.main := by
  have hmono : StrictMonoOn digamma (Ioi (0 : ℝ)) := by
    have hd := mo279575_strictConvexOn_logGamma.strictMonoOn_deriv
      (fun x hx => (mo279575_hasDerivAt_logGamma hx).differentiableAt)
    intro x hx y hy hxy
    simpa only [(mo279575_hasDerivAt_logGamma hx).deriv,
      (mo279575_hasDerivAt_logGamma hy).deriv] using hd hx hy hxy
  have hc : ContinuousOn Real.Gamma (Icc (1 : ℝ) 2) := by
    intro x hx
    exact (mo279575_differentiableAt_Gamma (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
  have heq : Real.Gamma (1 : ℝ) = Real.Gamma 2 := by
    norm_num [Real.Gamma_add_one]
  obtain ⟨x₀, hx, hderiv⟩ := exists_deriv_eq_zero (by norm_num : (1 : ℝ) < 2) hc heq
  have hpos : 0 < x₀ := lt_trans zero_lt_one hx.1
  have hzero : digamma x₀ = 0 := by
    simp [digamma, logDeriv_apply, hderiv]
  refine ⟨x₀, hpos, hzero, ?_, ?_⟩
  · intro y hy hyzero
    exact hmono.injOn hy hpos (hyzero.trans hzero.symm)
  · apply strictMonoOn_of_deriv_pos (convex_Ioi x₀)
    · intro y hy
      exact (mo279575_differentiableAt_Gamma (lt_trans hpos hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [isOpen_Ioi.interior_eq] at hy
      have hypos := lt_trans hpos hy
      have hval : 0 < digamma y := hzero ▸ hmono hpos hypos hy
      rw [digamma, logDeriv_apply] at hval
      exact (div_pos_iff_of_pos_right (Real.Gamma_pos_of_pos hypos)).mp hval
