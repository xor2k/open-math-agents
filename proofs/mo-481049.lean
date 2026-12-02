import OMAStatements.S_mo_481049

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory

open OMA.S_mo_481049 (tiltedKernel)

private theorem integral_tiltedKernel {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    (∫ u in Ioi a, tiltedKernel k a u) = k * (∫ u in Ioi a, exp (-u) * u ^ (k - 1)) := by
  let f : ℝ → ℝ := fun u => (u ^ k - a ^ k) * exp (-u)
  let g : ℝ → ℝ := fun u => exp (-u) * u ^ (k - 1)
  have hkernel : (∫ u in Ioi a, tiltedKernel k a u) = ∫ u in Ioi a, f u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := ha.trans hu
    dsimp [f, tiltedKernel]
    rw [Real.div_rpow ha.le hu_pos.le, mul_right_comm, sub_mul, one_mul,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu_pos k).ne']
  have hsubset : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha.le
  have hg : IntegrableOn g (Ioi a) := (Real.GammaIntegral_convergent hk).mono_set hsubset
  have hpow : IntegrableOn (fun u : ℝ => u ^ k * exp (-u)) (Ioi a) := by
    simpa only [add_sub_cancel_right, mul_comm] using
      (Real.GammaIntegral_convergent (add_pos hk zero_lt_one)).mono_set hsubset
  have hf : IntegrableOn f (Ioi a) := by
    simpa only [f, sub_mul, Pi.sub_def] using
      hpow.sub ((integrableOn_exp_neg_Ioi a).const_mul (a ^ k))
  -- The product in the integration-by-parts boundary term vanishes at both endpoints.
  have hderiv (u : ℝ) (hu : u ∈ Ici a) : HasDerivAt f (k * g u - f u) u := by
    have hu_pos : 0 < u := ha.trans_le hu
    have hp := Real.hasDerivAt_rpow_const (p := k) (Or.inl hu_pos.ne')
    have he : HasDerivAt (fun v : ℝ => exp (-v)) (-exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have hvalue : k * g u - f u =
        k * u ^ (k - 1) * exp (-u) + (u ^ k - a ^ k) * -exp (-u) := by
      dsimp [f, g]
      ring
    rw [hvalue]
    exact (hp.sub_const (a ^ k)).mul he
  have htop : Tendsto f atTop (𝓝 0) := by
    have hp : Tendsto (fun u : ℝ => u ^ k * exp (-u)) atTop (𝓝 0) := by
      simpa only [neg_mul, one_mul] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k 1 zero_lt_one
    have he : Tendsto (fun u : ℝ => exp (-u)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [f, sub_mul, mul_zero, sub_zero] using hp.sub (he.const_mul (a ^ k))
  have hIntegral : (∫ u in Ioi a, k * g u - f u) = 0 := by
    simpa only [f, sub_self, zero_mul, sub_zero] using
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((hg.const_mul k).sub hf) htop
  rw [integral_sub (hg.const_mul k) hf, integral_const_mul, sub_eq_zero] at hIntegral
  exact hkernel.trans hIntegral.symm

theorem OMA.solution : type_of% @OMA.S_mo_481049.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ μ B s t hs ht hcov
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
    rcases le_total s t with hst | hts
    · rw [min_eq_right ((inv_le_inv₀ ht hs).2 hst), min_eq_left hst,
        mul_inv_cancel₀ ht.ne', mul_one]
    · rw [min_eq_left ((inv_le_inv₀ hs ht).2 hts), min_eq_right hts,
        mul_left_comm s t, mul_inv_cancel₀ hs.ne', mul_one]
  · intro W T rate hT
    constructor
    · intro hW t hTt
      have ht : 0 < t := (inv_pos.mpr hT).trans_le hTt
      have h := hW t⁻¹ (inv_pos.mpr ht) ((inv_le_comm₀ ht hT).2 hTt)
      simpa only [inv_inv, mul_left_comm t rate, mul_inv_cancel₀ ht.ne', mul_one] using
        mul_le_mul_of_nonneg_left h ht.le
    · intro hW s hs hsT
      have h := hW s⁻¹ ((inv_le_inv₀ hT hs).2 hsT)
      simpa only [inv_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm s rate] using
        mul_le_mul_of_nonneg_left h hs.le
  · intro k a hk ha
    rw [integral_tiltedKernel hk ha, Gamma_add_one hk.ne', mul_div_mul_left _ _ hk.ne']
