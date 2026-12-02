import OMAStatements.S_mo_307820

/-!
The real part of a polynomial on the unit circle attains its minimum.
Its angular derivative vanishes precisely at the unit-circle roots of the
critical polynomial. If that polynomial vanishes identically, the real part
is constant along the circle.
-/

open Polynomial OMA.S_mo_307820

private theorem objective_eq_eval (P : ℂ[X]) (z : ℂ) :
    objective P z = ((weightedPolynomial P).eval z).re := by
  unfold objective weightedPolynomial
  congr 1
  rw [eval_multisetSum, Multiset.map_map]
  congr 1
  apply congrArg (fun g : ℂ → ℂ => (rootMultiset P).map g)
  funext w
  simp only [Function.comp_apply, eval_mul, eval_C, eval_comp, eval_X, div_eq_mul_inv,
    mul_comm w z]
  ac_rfl

private theorem isRoot_criticalPolynomial (Q : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).IsRoot z ↔ ((X * Q.derivative).eval z).im = 0 := by
  let p : ℂ[X] := X * Q.derivative
  let d := p.natDegree
  have hz₀ : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hunit : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hz]
    norm_num
  have hsum : (p.sum fun k c => monomial (d - k) (star c)).eval z =
      z ^ d * star (p.eval z) := by
    rw [eval_sum, eval_eq_sum (p := p)]
    simp only [Polynomial.sum, eval_monomial, star_sum, star_mul, star_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ d := le_natDegree_of_mem_supp k hk
    have hpow : z ^ d * star z ^ k = z ^ (d - k) := by
      calc
        z ^ d * star z ^ k = (z ^ (d - k) * z ^ k) * star z ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk']
        _ = z ^ (d - k) := by
          rw [mul_assoc, ← mul_pow, hunit, one_pow, mul_one]
    rw [← hpow]
    ac_rfl
  change (X ^ d * p - p.sum fun k c => monomial (d - k) (star c)).eval z = 0 ↔
    (p.eval z).im = 0
  rw [eval_sub, eval_mul, eval_pow, eval_X, hsum, ← mul_sub,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hz₀), sub_eq_zero, eq_comm,
    Complex.star_def, Complex.conj_eq_iff_im]

private theorem hasDerivAt_re_eval_circle (Q : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Q.eval (circleMap 0 1 x)).re)
      (-((X * Q.derivative).eval (circleMap 0 1 t)).im) t := by
  have h := (Q.hasDerivAt (circleMap 0 1 t)).scomp t (hasDerivAt_circleMap 0 1 t)
  have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hmul : circleMap 0 1 t * Complex.I * Q.derivative.eval (circleMap 0 1 t) =
      (circleMap 0 1 t * Q.derivative.eval (circleMap 0 1 t)) * Complex.I := by ac_rfl
  simpa only [Function.comp_apply, Complex.reCLM_apply, smul_eq_mul, eval_mul, eval_X,
    hmul, Complex.mul_I_re] using! h'

private theorem exists_min_candidate (Q : ℂ[X]) :
    ∃ z ∈ candidates Q, ‖z‖ = 1 ∧
      ∀ w : ℂ, ‖w‖ = 1 → (Q.eval z).re ≤ (Q.eval w).re := by
  classical
  let f : ℝ → ℝ := fun t => (Q.eval (circleMap 0 1 t)).re
  let s := Metric.sphere (0 : ℂ) 1
  have hnorm (z : ℂ) : z ∈ s ↔ ‖z‖ = 1 := by simp [s]
  have hrange : Set.range (circleMap 0 1) = s := by simp [s]
  have hcircle (t : ℝ) : circleMap 0 1 t ∈ s :=
    hrange ▸ Set.mem_range_self t
  have hderiv (t : ℝ) :
      HasDerivAt f (-((X * Q.derivative).eval (circleMap 0 1 t)).im) t :=
    hasDerivAt_re_eval_circle Q t
  by_cases hzero : criticalPolynomial Q = 0
  · have hderiv_zero (t : ℝ) : deriv f t = 0 := by
      have him := (isRoot_criticalPolynomial Q ((hnorm _).mp (hcircle t))).mp
        (by simp [hzero, IsRoot.def])
      rw [(hderiv t).deriv, him, neg_zero]
    have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt) hderiv_zero
    refine ⟨1, by simp [candidates, hzero], norm_one, ?_⟩
    intro w hw
    have hw' : w ∈ Set.range (circleMap 0 1) := hrange.symm ▸ (hnorm w).mpr hw
    obtain ⟨t, rfl⟩ := hw'
    simpa [f, circleMap_zero] using (hconst 0 t).le
  · have hcont : Continuous fun z : ℂ => (Q.eval z).re :=
      Complex.continuous_re.comp Q.continuous
    obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
      ⟨1, (hnorm 1).mpr norm_one⟩ hcont.continuousOn
    have hz' : z ∈ Set.range (circleMap 0 1) := hrange.symm ▸ hz
    obtain ⟨t, rfl⟩ := hz'
    have hmin' : IsMinOn f Set.univ t := fun u _ => hmin (hcircle u)
    have hlocal : IsLocalMin f t := hmin'.isLocalMin Filter.univ_mem
    have him := neg_eq_zero.mp ((hderiv t).deriv.symm.trans hlocal.deriv_eq_zero)
    have hzNorm := (hnorm _).mp hz
    have hroot := (isRoot_criticalPolynomial Q hzNorm).mpr him
    refine ⟨circleMap 0 1 t, ?_, hzNorm, fun w hw => hmin ((hnorm w).mpr hw)⟩
    rw [candidates, if_neg hzero]
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hzero).mpr hroot), hzNorm⟩

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := by
  classical
  intro P _ _
  obtain ⟨z, hz, hzNorm, hmin⟩ := exists_min_candidate (weightedPolynomial P)
  have hmin' (w : ℂ) (hw : ‖w‖ = 1) : objective P z ≤ objective P w := by
    simpa only [objective_eq_eval] using hmin w hw
  refine ⟨z, hz, ⟨⟨z, hzNorm, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hmin' w hw
  · intro w hw
    apply hmin'
    unfold candidates at hw
    split at hw
    · rw [Finset.mem_singleton.mp hw, norm_one]
    · exact (Finset.mem_filter.mp hw).2
