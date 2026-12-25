import OMAStatements.S_mo_302471

open Real Complex Filter Topology OMA.S_mo_302471

theorem OMA.solution : type_of% @OMA.S_mo_302471.main := by
  have nexp : ∀ p : ℝ, normSq (Complex.exp (p * I)) = 1 := by
    intro p
    rw [normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have nexp' : ∀ p : ℝ, normSq (Complex.exp (-(p * I))) = 1 := by
    intro p
    have := nexp (-p)
    rwa [ofReal_neg, neg_mul] at this
  have dexp : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Complex.exp (p * I)) (Complex.exp (p * I) * I) p := by
    intro p
    have h : HasDerivAt (fun p : ℝ => (p : ℂ) * I) I p := by
      simpa using (hasDerivAt_id p).ofReal_comp.mul_const I
    exact h.cexp
  have dexp' : ∀ p : ℝ, HasDerivAt (fun p : ℝ => Complex.exp (-(p * I)))
      (Complex.exp (-(p * I)) * -I) p := by
    intro p
    have h : HasDerivAt (fun p : ℝ => -((p : ℂ) * I)) (-I) p := by
      have := ((hasDerivAt_id p).ofReal_comp.mul_const I).neg
      simp only [ofReal_one, one_mul] at this
      exact this
    exact h.cexp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t a p ht
    unfold X Y
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      ← ofReal_mul, ← rpow_add ht, add_sub_cancel, rpow_one]
  · intro t a p ht
    have h1 : HasDerivAt (fun a : ℝ => t ^ a) (t ^ a * Real.log t) a :=
      (Real.hasStrictDerivAt_const_rpow ht a).hasDerivAt
    have h2 : HasDerivAt (fun a : ℝ => t ^ (1 - a)) (-(t ^ (1 - a) * Real.log t)) a := by
      have h := (Real.hasStrictDerivAt_const_rpow ht (1 - a)).hasDerivAt
      have := h.comp a ((hasDerivAt_id a).const_sub 1)
      simpa [Function.comp_def] using this
    refine ⟨_, _, _, _, h1.ofReal_comp.mul_const _, h2.ofReal_comp.mul_const _,
      (dexp p).const_mul _, (dexp' p).const_mul _, ?_, ?_, ?_⟩
    · simp only [map_mul, nexp, nexp', normSq_ofReal, Ga, Gp]
      ring
    · simp only [map_mul, nexp, nexp', normSq_ofReal, normSq_I, normSq_neg, Gp]
      ring
    · have e1 : Complex.exp (p * I) * (starRingEnd ℂ) (Complex.exp (p * I)) = 1 := by
        rw [mul_conj, nexp, ofReal_one]
      have e2 : Complex.exp (-(p * I)) * (starRingEnd ℂ) (Complex.exp (-(p * I))) = 1 := by
        rw [mul_conj, nexp', ofReal_one]
      have key : ∀ (u v w z : ℝ) (A B : ℂ), A * (starRingEnd ℂ) A = 1 → B * (starRingEnd ℂ) B = 1 →
          ((u : ℂ) * A * (starRingEnd ℂ) ((v : ℂ) * (A * I)) +
            (w : ℂ) * B * (starRingEnd ℂ) ((z : ℂ) * (B * -I))).re = 0 := by
        intro u v w z A B hA hB
        have : (u : ℂ) * A * (starRingEnd ℂ) ((v : ℂ) * (A * I)) +
            (w : ℂ) * B * (starRingEnd ℂ) ((z : ℂ) * (B * -I)) =
            ((w * z - u * v : ℝ) : ℂ) * I := by
          simp only [map_mul, map_neg, conj_ofReal, conj_I]
          push_cast
          linear_combination (-(u : ℂ) * v * I) * hA + ((w : ℂ) * z * I) * hB
        rw [this]
        simp
      exact key _ _ _ _ _ _ e1 e2
  · intro t0 h0 h01
    have hhalf : ∀ t : ℝ, 0 < t → Gp t (1 / 2) = 2 * t := by
      intro t ht
      unfold Gp
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht.le]
      ring
    have hG : ∀ t a : ℝ, 0 < t → 0 < Gp t a := by
      intro t a ht
      have := rpow_pos_of_pos ht a
      have := rpow_pos_of_pos ht (1 - a)
      unfold Gp
      positivity
    have hlog : Real.log t0 ≠ 0 := (Real.log_neg h0 h01).ne
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have T1 : Tendsto (fun t => Gp t (1 / 2) / Gp t0 (1 / 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => 2 * t / Gp t0 (1 / 2)) (𝓝[>] 0) (𝓝 (2 * 0 / Gp t0 (1 / 2))) :=
        (hid.const_mul 2).div_const _
      rw [mul_zero, zero_div] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hhalf t ht]
    refine ⟨T1, ?_, ?_, ?_⟩
    · have hl : Tendsto (fun t : ℝ => Real.log t * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
      have : Tendsto (fun t : ℝ => 2 * (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2 / Ga t0 (1 / 2)) (𝓝[>] 0)
          (𝓝 (2 * 0 ^ 2 / Ga t0 (1 / 2))) := ((hl.pow 2).const_mul 2).div_const _
      rw [zero_pow two_ne_zero, mul_zero, zero_div] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      unfold Ga
      rw [hhalf t ht', mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht'.le]
      ring
    · have hpos : 0 < Ga t0 0 := by
        have := hG t0 0 h0
        unfold Ga
        positivity
      have h2 : Tendsto (fun t => Real.log t ^ 2) (𝓝[>] 0) atTop := by
        have : Tendsto (fun t => -Real.log t) (𝓝[>] 0) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        refine ((tendsto_pow_atTop two_ne_zero).comp this).congr fun t => ?_
        simp [Function.comp_def]
      have h3 : Tendsto (fun t => Ga t 0) (𝓝[>] 0) atTop := by
        refine tendsto_atTop_mono' _ ?_ h2
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        have : 1 ≤ Gp t 0 := by
          unfold Gp
          rw [rpow_zero]
          nlinarith [sq_nonneg (t ^ (1 - 0 : ℝ))]
        unfold Ga
        nlinarith [sq_nonneg (Real.log t)]
      exact h3.atTop_div_const hpos
    · rintro ⟨C, δ, hC, hδ, h⟩
      have h1 : Tendsto (fun t => C * (Gp t (1 / 2) / Gp t0 (1 / 2))) (𝓝[>] 0) (𝓝 0) := by
        simpa using T1.const_mul C
      have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < δ := hid.eventually (gt_mem_nhds hδ)
      obtain ⟨t, ⟨a, b⟩, c⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
      have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
      have h4 := h t c b (1 / 2) hm
      rw [← mul_div_assoc, div_lt_one (hG t0 _ h0)] at a
      linarith
  · intro t r r1 q q1 b c ht hbc hr hq hr1 hq1 hpos
    constructor
    · intro s
      have hr0 := (hpos s).ne'
      have d2 : HasDerivAt (fun s => t / r s) (-(t * r1 s) / r s ^ 2) s := by
        have := (hasDerivAt_const s t).div (hr s) hr0
        refine this.congr_deriv ?_
        ring
      have e1 := (dexp (q s)).scomp s (hq s)
      have e2 := (dexp' (q s)).scomp s (hq s)
      refine ⟨_, _, (hr s).ofReal_comp.mul e1, d2.ofReal_comp.mul e2, ?_⟩
      have key : ∀ (u v : ℝ) (A J : ℂ), normSq A = 1 → J.re = 0 → normSq J = 1 →
          ∀ w : ℝ, normSq ((u : ℂ) * A + (v : ℂ) * (w • (A * J))) = u ^ 2 + (v * w) ^ 2 := by
        intro u v A J hA hJ hJ1 w
        have : (u : ℂ) * A + (v : ℂ) * (w • (A * J)) = A * ((u : ℂ) + ((v * w : ℝ) : ℂ) * J) := by
          rw [real_smul]
          push_cast
          ring
        rw [this, map_mul, hA, one_mul]
        have hJi : J.im * J.im = 1 := by
          have := hJ1
          rw [normSq_apply, hJ] at this
          linarith
        rw [normSq_apply]
        simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, hJ]
        linear_combination (v * w) ^ 2 * hJi
      rw [key _ _ _ _ (nexp _) I_re normSq_I, key _ _ _ _ (nexp' _) (by simp) (by simp)]
      field_simp
    · have hrc : Continuous r := continuous_iff_continuousAt.2 fun s => (hr s).continuousAt
      have c1 : Continuous fun s => r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) +
          q1 s ^ 2 * (r s ^ 2 + t ^ 2 / r s ^ 2) := by
        have a : Continuous fun s => t ^ 2 / r s ^ 4 :=
          continuous_const.div (hrc.pow 4) fun s => (pow_pos (hpos s) 4).ne'
        have b : Continuous fun s => t ^ 2 / r s ^ 2 :=
          continuous_const.div (hrc.pow 2) fun s => (pow_pos (hpos s) 2).ne'
        exact ((hr1.pow 2).mul (continuous_const.add a)).add ((hq1.pow 2).mul ((hrc.pow 2).add b))
      have hint : ∫ s in b..c, q1 s = q c - q b :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hq s) (hq1.intervalIntegrable _ _)
      have hle : ∀ s, Real.sqrt (2 * t) * |q1 s| ≤ Real.sqrt (r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) +
          q1 s ^ 2 * (r s ^ 2 + t ^ 2 / r s ^ 2)) := by
        intro s
        have hr0 := hpos s
        have h2t : 2 * t ≤ r s ^ 2 + t ^ 2 / r s ^ 2 := by
          have : r s ^ 2 + t ^ 2 / r s ^ 2 - 2 * t = (r s ^ 2 - t) ^ 2 / r s ^ 2 := by
            field_simp
            ring
          have : 0 ≤ (r s ^ 2 - t) ^ 2 / r s ^ 2 := by positivity
          linarith
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : 0 ≤ r1 s ^ 2 * (1 + t ^ 2 / r s ^ 4) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2t (sq_nonneg (q1 s))]
      rw [← hint]
      calc Real.sqrt (2 * t) * |∫ s in b..c, q1 s|
          ≤ Real.sqrt (2 * t) * ∫ s in b..c, |q1 s| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hbc) (Real.sqrt_nonneg _)
        _ = ∫ s in b..c, Real.sqrt (2 * t) * |q1 s| := (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ _ := intervalIntegral.integral_mono_on hbc
            ((continuous_const.mul hq1.abs).intervalIntegrable _ _)
            (c1.sqrt.intervalIntegrable _ _) (fun s _ => hle s)
  · intro t ht
    rw [Real.sq_sqrt ht.le]
    congr 1
    field_simp
    ring
