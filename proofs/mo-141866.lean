import OMAStatements.S_mo_141866

open OMA.S_mo_141866 MeasureTheory Set Function Filter
open scoped NNReal Interval Topology

theorem OMA.solution : type_of% @OMA.S_mo_141866.main := by
  intro E _ _ _ T L hsmall μ hint hnon hlip
  let A (x : Path T E) : Path T E :=
    ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), μ x s, by
      have h : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, μ x s) (Time T) := by
        simpa only [uIcc_of_le T.coe_nonneg] using
          intervalIntegral.continuousOn_primitive_interval' (hint x) left_mem_uIcc
      exact h.domRestrict⟩
  have hA (x y : Path T E) : dist (A x) (A y) ≤ ((L * T : ℝ≥0) : ℝ) * dist x y := by
    apply (ContinuousMap.dist_le (mul_nonneg (L * T).coe_nonneg dist_nonneg)).2
    intro t
    have hsub (z : Path T E) : IntervalIntegrable (μ z) volume 0 (t : ℝ) :=
      (hint z).mono_set (by
        rw [uIcc_of_le t.property.1, uIcc_of_le T.coe_nonneg]
        exact Icc_subset_Icc le_rfl t.property.2)
    change dist (∫ s in (0 : ℝ)..(t : ℝ), μ x s) (∫ s in (0 : ℝ)..(t : ℝ), μ y s) ≤ _
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hsub x) (hsub y)]
    calc
      _ ≤ ((L : ℝ) * dist x y) * |(t : ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [uIoc_of_le t.property.1] at hs
        let r : Time T := ⟨s, hs.1.le, hs.2.trans t.property.2⟩
        rw [← dist_eq_norm]
        exact hlip x y r
      _ ≤ ((L : ℝ) * dist x y) * (T : ℝ) := by
        rw [sub_zero, abs_of_nonneg t.property.1]
        exact mul_le_mul_of_nonneg_left t.property.2 (mul_nonneg L.coe_nonneg dist_nonneg)
      _ = _ := by rw [NNReal.coe_mul, mul_right_comm]
  let F (b x : Path T E) : Path T E := b + A x
  have hF (b : Path T E) : ContractingWith (L * T) (F b) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    simpa only [F, dist_add_left] using hA x y
  let S (b : Path T E) : Path T E := (hF b).fixedPoint (F b)
  refine ⟨S, ?_, ?_, ?_⟩
  · apply (show LipschitzWith ((1 - L * T)⁻¹) S from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro b c
    rw [NNReal.coe_inv, NNReal.coe_sub hsmall.le, NNReal.coe_one, ← div_eq_inv_mul]
    exact (hF b).fixedPoint_lipschitz_in_map (hF c)
      (fun z => (dist_add_right b c (A z)).le)
  · intro b c t hbc
    have hstep {x y : Path T E} (hxy : Past t x y) : Past t (F b x) (F c y) := by
      intro r hr
      have hAeq : A x r = A y r := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le r.property.1] at hs
        let q : Time T := ⟨s, hs.1, hs.2.trans r.property.2⟩
        exact hnon x y q (fun p hp => hxy p (hp.trans (hs.2.trans hr)))
      change b r + A x r = c r + A y r
      rw [hbc r hr, hAeq]
    -- Agreement on the past is preserved by each Picard iteration.
    have hiter (n : ℕ) : Past t ((F b)^[n] b) ((F c)^[n] c) := by
      induction n with
      | zero => exact hbc
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        exact hstep ih
    intro r hr
    have heval : Continuous (fun z : Path T E => z r) := continuous_eval_const r
    have hb := heval.continuousAt.tendsto.comp ((hF b).tendsto_iterate_fixedPoint b)
    have hc := heval.continuousAt.tendsto.comp ((hF c).tendsto_iterate_fixedPoint c)
    exact tendsto_nhds_unique (hb.congr' (Eventually.of_forall (fun n => hiter n r hr))) hc
  · intro b x
    constructor
    · intro hx
      apply (hF b).fixedPoint_unique
      show F b x = x
      exact ContinuousMap.ext fun t => (hx t).symm
    · rintro rfl
      intro t
      exact (congrArg (fun z : Path T E => z t) (hF b).fixedPoint_isFixedPt.eq).symm
