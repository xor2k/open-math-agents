import OMAStatements.S_mo_317021

open MeasureTheory Set

-- adapted from `Kf_cont` in proofs/oeis-a258924.lean
private lemma primitive_continuous {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, u s) (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using
    intervalIntegral.continuousOn_primitive_interval' hu left_mem_uIcc

-- adapted from `Kf_deriv` in proofs/oeis-a258924.lean
private lemma primitive_hasDerivAt {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1)
    (hm : Measurable u) {x : ℝ} (hx : x ∈ Icc 0 1) (hcont : ContinuousAt u x) :
    HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, u s) (u x) x := by
  have hux : IntervalIntegrable u volume 0 x := hu.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2)
  exact intervalIntegral.integral_hasDerivAt_right hux
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- The product of the two weighted primitives has zero derivative. -/
theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hf hfi heq
  let k : ℝ → ℝ := fun x => Real.exp (-(b * x))
  let g : ℝ → ℝ := fun x => k x * f x
  let A : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, k s
  let F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, g s
  have hk : Continuous k := by unfold k; fun_prop
  have hkpos (x : ℝ) : 0 < k x := Real.exp_pos _
  have hApos (x : ℝ) (hx : 0 < x) : 0 < A x :=
    intervalIntegral.integral_pos hx hk.continuousOn
      (fun s _ => (hkpos s).le) ⟨x, ⟨hx.le, le_rfl⟩, hkpos x⟩
  have hkernel (x s : ℝ) :
      c * Real.exp (b * (x - s)) = (c * Real.exp (b * x)) * k s := by
    unfold k
    rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv, mul_assoc]
  have hnormalized (x : ℝ) (hx : x ∈ Ioc 0 1) : f x * A x + F x = 0 := by
    have h₁ : (∫ s in (0 : ℝ)..x, c * Real.exp (b * s)) =
        (c * Real.exp (b * x)) * A x := by
      calc
        _ = ∫ s in (0 : ℝ)..x, c * Real.exp (b * (x - s)) := by
          symm
          simpa only [sub_self, sub_zero] using
            (intervalIntegral.integral_comp_sub_left
              (a := (0 : ℝ)) (b := x) (fun s => c * Real.exp (b * s)) x)
        _ = _ := by
          simp only [hkernel, intervalIntegral.integral_const_mul, A]
    have h₂ : (∫ s in (0 : ℝ)..x, c * Real.exp (b * (x - s)) * f s) =
        (c * Real.exp (b * x)) * F x := by
      simp only [hkernel, mul_assoc, intervalIntegral.integral_const_mul, F, g]
    have h := heq x hx
    rw [h₁, h₂] at h
    have hmul : (c * Real.exp (b * x)) * (f x * A x + F x) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc (Real.exp_ne_zero _))
  have hki : IntervalIntegrable k volume 0 1 := hk.intervalIntegrable _ _
  have hgi : IntervalIntegrable g volume 0 1 := hfi.continuousOn_mul hk.continuousOn
  have hAc : ContinuousOn A (Icc 0 1) := primitive_continuous hki
  have hFc : ContinuousOn F (Icc 0 1) := primitive_continuous hgi
  have hgc : ContinuousOn g (Ioo 0 1) := by
    have hquot : ContinuousOn (fun x => -F x / A x) (Ioo 0 1) :=
      ((hFc.mono Ioo_subset_Icc_self).neg).div (hAc.mono Ioo_subset_Icc_self)
        (fun x hx => (hApos x hx.1).ne')
    refine ((hk.continuousOn : ContinuousOn k (Ioo 0 1)).mul hquot).congr ?_
    intro x hx
    have hfx : f x = -F x / A x :=
      (eq_div_iff (hApos x hx.1).ne').2 (by
        linarith [hnormalized x ⟨hx.1, hx.2.le⟩])
    exact congrArg (k x * ·) hfx
  have hprod (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt (fun y => A y * F y) 0 x := by
    have hx' : x ∈ Icc 0 1 := Ioo_subset_Icc_self hx
    have hdA : HasDerivAt A (k x) x :=
      primitive_hasDerivAt hki hk.measurable hx' hk.continuousAt
    have hdF : HasDerivAt F (g x) x :=
      primitive_hasDerivAt hgi (hk.measurable.mul hf) hx'
        (hgc.continuousAt (isOpen_Ioo.mem_nhds hx))
    have hzero : k x * F x + A x * g x = 0 := by
      dsimp only [g]
      linear_combination k x * hnormalized x ⟨hx.1, hx.2.le⟩
    simpa only [hzero] using hdA.fun_mul hdF
  intro t ht
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun x => A x * F x) (fun _ => 0) ht.1
    ((hAc.mul hFc).mono (Icc_subset_Icc le_rfl ht.2))
    (fun x hx => hprod x ⟨hx.1, hx.2.trans_le ht.2⟩)
  have hAF : A t * F t = 0 := by
    have h := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht.1.ne')
    simpa [A, F] using h
  have hFt : F t = 0 := (mul_eq_zero.mp hAF).resolve_left (hApos t ht.1).ne'
  have h := hnormalized t ht
  rw [hFt, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (hApos t ht.1).ne'
