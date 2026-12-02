import OMAStatements.S_mo_420673

open BrownianRecordAge Filter Set MeasureTheory
open scoped Topology

private theorem tail_eq {a : ℝ} (ha : 0 < a) :
    lifetimeTail a = 2 / Real.sqrt a := by
  rw [lifetimeTail, integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) / 2 < -1) ha,
    show -(3 : ℝ) / 2 + 1 = -(1 / 2) by norm_num, Real.rpow_neg ha.le,
    ← Real.sqrt_eq_rpow]
  ring

private theorem survival_add {a s : ℝ} (has : 0 < a + s) (t : ℝ) :
    survival a (s + t) = survival a s * survival (a + s) t := by
  rw [survival, survival, survival, ← add_assoc,
    div_mul_div_cancel₀ (Real.sqrt_ne_zero'.2 has)]

private theorem survival_deriv {a s : ℝ} (has : 0 < a + s) :
    HasDerivAt (survival a) (-survival a s / (2 * (a + s))) s := by
  have hSqrt := ((hasDerivAt_id' s).const_add a).sqrt has.ne'
  have hDenom := Real.sqrt_ne_zero'.2 has
  unfold survival
  refine ((hasDerivAt_const s (Real.sqrt a)).fun_div hSqrt hDenom).congr_deriv ?_
  rw [zero_mul, zero_sub, Real.sq_sqrt has.le]
  field_simp [hDenom, has.ne']

private theorem survival_pos {a s : ℝ} (ha : 0 < a) (has : 0 < a + s) :
    0 < survival a s :=
  div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 has)

private theorem survival_sq {a s : ℝ} (ha : 0 ≤ a) (has : 0 ≤ a + s) :
    survival a s ^ 2 = a / (a + s) := by
  rw [survival, div_pow, Real.sq_sqrt ha, Real.sq_sqrt has]

private theorem survival_lt {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : 0 < s) :
    survival a s < survival b s := by
  have hb := ha.trans hab
  have has := add_pos ha hs
  have hbs := add_pos hb hs
  apply (sq_lt_sq₀ (survival_pos ha has).le (survival_pos hb hbs).le).1
  rw [survival_sq ha.le has.le, survival_sq hb.le hbs.le, div_lt_div_iff₀ has hbs]
  nlinarith only [mul_lt_mul_of_pos_right hab hs]

private theorem oneStep_tendsto {a : ℝ} (ha : 0 < a) {stay continuation : ℝ → ℝ}
    {d atReset : ℝ} (hStay : HasDerivAt stay d a)
    (hRestart : Tendsto continuation (𝓝[>] (0 : ℝ)) (𝓝 atReset)) :
    Tendsto (fun s => (oneStep a stay continuation s - stay a) / s) (𝓝[>] (0 : ℝ))
      (𝓝 (d + (atReset - stay a) / (2 * a))) := by
  have hzero : survival a 0 = 1 := by
    simp [survival, Real.sqrt_ne_zero'.2 ha]
  have hSurvival : HasDerivAt (survival a) (-(1 / (2 * a))) 0 := by
    simpa only [add_zero, hzero, neg_div] using
      survival_deriv (a := a) (s := 0) (by simpa using ha)
  have hSurvivalLimit : Tendsto (survival a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← hzero]
    exact hSurvival.continuousAt.continuousWithinAt
  have hStayLimit :
      Tendsto (fun s => (stay (a + s) - stay a) / s) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hStay.tendsto_slope_zero_right
  have hResetLimit : Tendsto (fun s => (1 - survival a s) / s) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (2 * a))) := by
    simpa only [zero_add, hzero, sub_self, sub_zero, neg_neg, smul_eq_mul, div_eq_inv_mul] using
      (hSurvival.const_sub 1).tendsto_slope_zero_right
  have hLimit := (hSurvivalLimit.mul hStayLimit).add
    (hResetLimit.mul (hRestart.sub tendsto_const_nhds (b := stay a)))
  simp only [one_mul, one_div, inv_mul_eq_div] at hLimit
  refine hLimit.congr' (Eventually.of_forall fun s => ?_)
  dsimp [oneStep]
  simp only [div_eq_mul_inv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_420673.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a s ha hs
    have has := add_pos_of_pos_of_nonneg ha hs
    rw [tail_eq ha, tail_eq has, survival]
    field_simp [Real.sqrt_ne_zero'.2 ha, Real.sqrt_ne_zero'.2 has]
  · intro a s t ha hs
    exact survival_add (add_pos_of_pos_of_nonneg ha hs) t
  · exact fun _ _ => survival_deriv
  · exact fun _ _ _ => survival_lt
  · intro a s t ha hs ht
    have has := add_pos ha hs
    calc
      survival a s * survival a t < survival a s * survival (a + s) t :=
        mul_lt_mul_of_pos_left (survival_lt ha (lt_add_of_pos_right a hs) ht) (survival_pos ha has)
      _ = survival a (s + t) := (survival_add has t).symm
  · intro a ha stay continuation d atReset hStay hRestart
    exact oneStep_tendsto ha hStay hRestart
