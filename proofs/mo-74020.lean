import OMAStatements.S_mo_74020

open OMA.S_mo_74020

private theorem mo74020_snd (p : P) :
    DifferentiableAt ℝ Prod.snd p ∧ dx Prod.snd p = 0 ∧ dy Prod.snd p = 1 := by
  have h : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  exact ⟨h.differentiableAt, by simp [dx, h.fderiv], by simp [dy, h.fderiv]⟩

private theorem mo74020_shift (K : ℝ) (p : P) :
    DifferentiableAt ℝ (fun r : P => r.2 + K) p ∧
      dx (fun r : P => r.2 + K) p = 0 ∧ dy (fun r : P => r.2 + K) p = 1 := by
  have h : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hw := h.add_const K
  exact ⟨hw.differentiableAt, by simp [dx, hw.fderiv], by simp [dy, hw.fderiv]⟩

private theorem mo74020_exp (k : ℝ) (p : P) :
    DifferentiableAt ℝ (fun r : P => r.2 + Real.exp (k * (r.1 + 1))) p ∧
      dx (fun r : P => r.2 + Real.exp (k * (r.1 + 1))) p =
        k * Real.exp (k * (p.1 + 1)) ∧
      dy (fun r : P => r.2 + Real.exp (k * (r.1 + 1))) p = 1 := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hw := h₂.add ((h₁.add_const 1).const_mul k).exp
  have hfd : fderiv ℝ (fun r : P => r.2 + Real.exp (k * (r.1 + 1))) p = _ :=
    hw.fderiv
  refine ⟨hw.differentiableAt, ?_, ?_⟩
  · simp [dx, hfd, mul_comm]
  · simp [dy, hfd]

theorem OMA.solution : type_of% @OMA.S_mo_74020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d g X L U hU hg hL hLX hX
    let z : P → ℝ := g ∘ L
    refine ⟨z, ?_, ?_⟩
    · intro s hs
      change g (L (X (s, 0))) = g s
      rw [hLX (s, 0) hs]
    · intro q hq
      dsimp only
      have hz : DifferentiableAt ℝ z (X q) :=
        hg.differentiableAt.comp (X q) (hL q hq)
      have hval : z (X q) = g q.1 := congrArg g (hLX q hq)
      refine ⟨hz, hval, ?_⟩
      intro hA hY
      refine ⟨hz, hA, hY, ?_⟩
      let A := c (X q) * z (X q) + d (X q)
      let B := a (X q) * z (X q) + b (X q)
      have hcurve : HasDerivAt (fun t => X (q.1, t)) (A, -B) q.2 := by
        simpa [A, B, hval] using hX q hq
      have hc : Continuous (fun t : ℝ => (q.1, t)) :=
        continuous_const.prodMk continuous_id
      have hm : ∀ᶠ t in nhds q.2, (q.1, t) ∈ U :=
        hc.continuousAt.eventually (hU.mem_nhds hq)
      have heq : (fun t : ℝ => z (X (q.1, t))) =ᶠ[nhds q.2] (fun _ => g q.1) :=
        hm.mono fun t ht => congrArg g (hLX (q.1, t) ht)
      have hconst : HasDerivAt (fun t : ℝ => z (X (q.1, t))) 0 q.2 :=
        (hasDerivAt_const q.2 (g q.1)).congr_of_eventuallyEq heq
      have hcomp := hz.hasFDerivAt.comp_hasDerivAt q.2 hcurve
      have hzero : fderiv ℝ z (X q) (A, -B) = 0 :=
        hcomp.unique hconst
      have hv : ((A, -B) : P) = A • ((1, 0) : P) + (-B) • ((0, 1) : P) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul] at hzero
      change A * dx z (X q) + (-B) * dy z (X q) = 0 at hzero
      change B / A = dx z (X q) / dy z (X q)
      apply (div_eq_div_iff hA hY).2
      linear_combination -hzero
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1,
      contDiff_const, contDiff_const, contDiff_const, contDiff_const, ?_⟩
    intro K
    refine ⟨Prod.snd, fun p => p.2 + K, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · intro p
      obtain ⟨hz, hxz, hyz⟩ := mo74020_snd p
      obtain ⟨hw, hxw, hyw⟩ := mo74020_shift K p
      exact ⟨⟨hz, by simp, by simp [hyz], by simp [ratio, hxz]⟩,
        ⟨hw, by simp, by simp [hyw], by simp [ratio, hxw]⟩,
        by simp [ratio, hxz, hxw], by simp⟩
  · intro ε hε
    let k := min (1 / 2 : ℝ) (ε / (2 * Real.exp 1))
    have he : 0 < Real.exp 1 := Real.exp_pos _
    have hk : 0 < k := lt_min (by norm_num) (div_pos hε (by positivity))
    have hk₁ : k ≤ 1 / 2 := min_le_left _ _
    have hkε : k ≤ ε / (2 * Real.exp 1) := min_le_right _ _
    refine ⟨fun _ => k, fun p => -k * p.2, fun _ => 0, fun _ => 1,
      Prod.snd, fun p => p.2 + Real.exp (k * (p.1 + 1)),
      contDiff_const, ?_, contDiff_const, contDiff_const, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · fun_prop
    · intro p hp
      obtain ⟨hz, hxz, hyz⟩ := mo74020_snd p
      obtain ⟨hw, hxw, hyw⟩ := mo74020_exp k p
      have hp₁ : p.1 ∈ Set.Icc (-1 : ℝ) 1 := hp.1
      have hlo : 0 ≤ k * (p.1 + 1) := mul_nonneg hk.le (by linarith [hp₁.1])
      have hhi : k * (p.1 + 1) ≤ 1 := by
        calc
          k * (p.1 + 1) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith [hp₁.2]) hk.le
          _ ≤ 1 := by linarith
      have hb : k * Real.exp (k * (p.1 + 1)) ≤ ε / 2 := by
        calc
          k * Real.exp (k * (p.1 + 1)) ≤ k * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi) hk.le
          _ ≤ ε / 2 := by
            have hh := (le_div_iff₀ (show 0 < 2 * Real.exp 1 by positivity)).mp hkε
            linarith only [hh]
      refine ⟨by simpa using hk.ne', ⟨hz, by simp, by simp [hyz], ?_⟩,
        ⟨hw, by simp, by simp [hyw], ?_⟩, ?_, ?_⟩
      · simp [ratio, hxz]
      · simp [ratio, hxw, hyw]
        ring
      · simp [ratio, hxz, hxw, hyw, abs_of_nonneg (mul_nonneg hk.le (Real.exp_pos _).le)]
        linarith
      · simp [abs_of_nonneg (Real.exp_pos (k * (p.1 + 1))).le]
        exact hlo
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun p => p.1 ^ 2 + p.2 ^ 2,
      Prod.snd, contDiff_const, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_⟩
    · fun_prop
    · fun_prop
    · intro p hp
      obtain ⟨hz, hxz, hyz⟩ := mo74020_snd p
      have hd : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
        intro h
        have h₁ : p.1 = 0 := by nlinarith [sq_nonneg p.2]
        have h₂ : p.2 = 0 := by nlinarith [sq_nonneg p.1]
        exact hp (Prod.ext h₁ h₂)
      exact ⟨hz, by simpa using hd, by simp [hyz], by simp [ratio, hxz]⟩
    · intro w hw
      exact hw.2.1 (by norm_num)
