import OMAStatements.S_mo_184975

open Filter Set OMA.S_mo_184975
open scoped Topology

private lemma radiusLog_pos {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) : 0 < radiusLog r :=
  neg_pos.mpr (Real.log_neg hr hr₁)

private lemma radialDensity_pos (η : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    0 < radialDensity η r :=
  Real.rpow_pos_of_pos (radiusLog_pos hr hr₁) _

private lemma radiusLog_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt radiusLog (-r⁻¹) r :=
  (Real.hasDerivAt_log hr.ne').neg

private lemma logPrimitive_hasDerivAt (η : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logPrimitive η) (s ^ (-η)) s := by
  by_cases hη : η = 1
  · subst η
    simpa +unfoldPartialApp [logPrimitive, Real.rpow_neg_one] using Real.hasDerivAt_log hs.ne'
  · have hδ : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
    have hexponent : 1 - η - 1 = -η := by ring
    simpa +unfoldPartialApp [logPrimitive, hη, hexponent, hδ] using
      (Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hs.ne')).div_const (1 - η)

private lemma radialPotential_hasDerivAt (η : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    HasDerivAt (radialPotential η) (radialSlope η r) r := by
  simpa +unfoldPartialApp only [radialPotential, radialSlope, radialDensity, Function.comp_def,
    div_eq_mul_inv, neg_mul, mul_neg] using
    (logPrimitive_hasDerivAt η (radiusLog_pos hr hr₁)).comp r (radiusLog_hasDerivAt hr)

private lemma radialSlope_hasDerivAt (η : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    HasDerivAt (radialSlope η) (radialCurvature η r) r := by
  have hlog := radiusLog_pos hr hr₁
  have hdensity : HasDerivAt (radialDensity η)
      ((-η * radiusLog r ^ (-η - 1)) * -r⁻¹) r :=
    (Real.hasDerivAt_rpow_const (p := -η) (Or.inl hlog.ne')).comp r (radiusLog_hasDerivAt hr)
  apply (hdensity.neg.div (hasDerivAt_id r) hr.ne').congr_deriv
  simp only [radialCurvature, transverseRatio, Pi.neg_apply, radialDensity, id_eq, mul_one]
  rw [Real.rpow_sub_one hlog.ne']
  field_simp [hr.ne', hlog.ne']
  ring

private lemma radialSlope_neg (η : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    radialSlope η r < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (radialDensity_pos η hr hr₁)) hr

/-- The negative derivative gives strict antitonicity by the same mean-value argument
used for the lower binomial tail in `proofs/mo-342070.lean`. -/
private lemma radialPotential_strictAntiOn (η : ℝ) :
    StrictAntiOn (radialPotential η) (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    exact (radialPotential_hasDerivAt η hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioo] at hr
    rw [(radialPotential_hasDerivAt η hr.1 hr.2).deriv]
    exact radialSlope_neg η hr.1 hr.2

private lemma radiusLog_tendsto_atTop : Tendsto radiusLog (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private lemma radialPotential_tendsto_atTop {η : ℝ} (hη : η ≤ 1) :
    Tendsto (radialPotential η) (𝓝[>] 0) atTop := by
  rcases hη.lt_or_eq with hη | rfl
  · have hδ := sub_pos.mpr hη
    have hpow := (tendsto_rpow_atTop hδ).comp radiusLog_tendsto_atTop
    simpa +unfoldPartialApp [radialPotential, logPrimitive, hη.ne, Function.comp_def] using
      hpow.atTop_div_const hδ
  · simpa +unfoldPartialApp [radialPotential, logPrimitive, Function.comp_def] using
      Real.tendsto_log_atTop.comp radiusLog_tendsto_atTop

private lemma radialPotential_tendsto_zero {η : ℝ} (hη : 1 < η) :
    Tendsto (radialPotential η) (𝓝[>] 0) (𝓝 0) := by
  have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hη)).comp radiusLog_tendsto_atTop
  simpa +unfoldPartialApp [radialPotential, logPrimitive, hη.ne', Function.comp_def, neg_sub] using
    hpow.div_const (1 - η)

private lemma annulusRatio_tendsto_zero (η R r : ℝ) (hη : η ≤ 1) :
    Tendsto (annulusRatio η R r) (𝓝[>] 0) (𝓝 0) := by
  have hden : Tendsto (fun e => radialPotential η e - radialPotential η R) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-radialPotential η R) (radialPotential_tendsto_atTop hη)
  exact hden.const_div_atTop (radialPotential η r - radialPotential η R)

theorem OMA.solution : type_of% @OMA.S_mo_184975.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η r hr hr₁
    exact ⟨radialPotential_hasDerivAt η hr hr₁, radialSlope_hasDerivAt η hr hr₁,
      radialSlope_neg η hr hr₁⟩
  · intro η r a b hr hr₁
    have hgenerator : a * radialCurvature η r / 2 + b * radialSlope η r / (2 * r) =
        (a * transverseRatio η r - b) * radialDensity η r / (2 * r ^ 2) := by
      unfold radialCurvature radialSlope
      field_simp [hr.ne']
      ring
    refine ⟨hgenerator, fun hab => ?_⟩
    rw [hgenerator]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (radialDensity_pos η hr hr₁).le)
      (by positivity)
  · intro η R r e he her hrR hR
    have he_mem : e ∈ Ioo (0 : ℝ) 1 := ⟨he, her.trans (hrR.trans hR)⟩
    have hr_mem : r ∈ Ioo (0 : ℝ) 1 := ⟨he.trans her, hrR.trans hR⟩
    have hR_mem : R ∈ Ioo (0 : ℝ) 1 := ⟨hr_mem.1.trans hrR, hR⟩
    have hnum := sub_pos.mpr (radialPotential_strictAntiOn η hr_mem hR_mem hrR)
    have hlt := sub_lt_sub_right (radialPotential_strictAntiOn η he_mem hr_mem her)
      (radialPotential η R)
    have hden := hnum.trans hlt
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr hlt⟩
  · exact annulusRatio_tendsto_zero
  · intro η R r hη hr hrR hR
    have hrLog := radiusLog_pos hr (hrR.trans hR)
    have hRLog := radiusLog_pos (hr.trans hrR) hR
    have hbase : 1 < radiusLog r / radiusLog R :=
      (one_lt_div hRLog).mpr (neg_lt_neg (Real.log_lt_log hr hrR))
    have hpowPos := Real.rpow_pos_of_pos (div_pos hrLog hRLog) (1 - η)
    have hpowLt := Real.rpow_lt_one_of_one_lt_of_neg hbase (sub_neg.mpr hη)
    refine ⟨?_, sub_pos.mpr hpowLt, sub_lt_self _ hpowPos⟩
    have hδ : 1 - η ≠ 0 := sub_ne_zero.mpr hη.ne
    have hRpow := Real.rpow_pos_of_pos hRLog (1 - η)
    have hRpotential : radialPotential η R ≠ 0 := by
      simpa only [radialPotential, logPrimitive, if_neg hη.ne'] using div_ne_zero hRpow.ne' hδ
    have hden := (radialPotential_tendsto_zero hη).sub
      (tendsto_const_nhds (x := radialPotential η R))
    have hlimit := (tendsto_const_nhds (x := radialPotential η r - radialPotential η R)).div
      hden (sub_ne_zero.mpr (Ne.symm hRpotential))
    have hvalue : (radialPotential η r - radialPotential η R) / (0 - radialPotential η R) =
        1 - (radiusLog r / radiusLog R) ^ (1 - η) := by
      rw [Real.div_rpow hrLog.le hRLog.le]
      simp only [radialPotential, logPrimitive, if_neg hη.ne', zero_sub]
      field_simp [hδ, hRpow.ne']
      ring
    exact hvalue ▸ hlimit
  · intro η
    change Tendsto (fun r => 1 - η / radiusLog r) (𝓝[>] 0) (𝓝 1)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (radiusLog_tendsto_atTop.const_div_atTop η)
  · intro η r hη hr hsmall
    have hlog : 2 * η < radiusLog r := by
      have h := Real.log_lt_log hr hsmall
      rw [Real.log_exp] at h
      unfold radiusLog
      linarith
    have hη₀ : 0 < η := zero_lt_one.trans hη
    have hlog₀ : 0 < radiusLog r := (mul_pos (by positivity) hη₀).trans hlog
    have hquot : η / radiusLog r < (1 / 2 : ℝ) :=
      (div_lt_iff₀ hlog₀).mpr (by linarith)
    unfold transverseRatio
    exact ⟨by linarith, sub_lt_self _ (div_pos hη₀ hlog₀)⟩
  · intro η R r p hη hr hp hle
    refine le_antisymm (ge_of_tendsto (annulusRatio_tendsto_zero η R r hη) ?_) hp
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (eventually_lt_nhds hr)] with e he her
    exact hle e he her
