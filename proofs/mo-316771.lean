import OMAStatements.S_mo_316771

open OMA.S_mo_316771
open scoped ModularForm

namespace O259W316771

theorem petersson_norm (σ : UpperHalfPlane) :
    ‖UpperHalfPlane.petersson 12 ModularForm.discriminant ModularForm.discriminant σ‖ =
      faltingsMetric σ ^ 2 := by
  have hy : 0 < σ.im := σ.im_pos
  simp only [UpperHalfPlane.petersson, faltingsMetric, norm_mul, Complex.norm_conj, norm_zpow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  norm_num
  ring

theorem fm_pos (τ : UpperHalfPlane) : 0 < faltingsMetric τ :=
  mul_pos (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)) (pow_pos τ.im_pos 6)

theorem fm_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) :
    faltingsMetric (γ • τ) = faltingsMetric τ := by
  have hs : ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant :=
    SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
      ModularForm.discriminant_T_invariant γ
  have hp := UpperHalfPlane.petersson_slash_SL 12 ModularForm.discriminant
    ModularForm.discriminant γ τ
  rw [hs] at hp
  have e := congrArg norm hp
  rw [petersson_norm, petersson_norm] at e
  exact ((pow_left_inj₀ (fm_pos _).le (fm_pos _).le two_ne_zero).mp e).symm

theorem prod_lim : Filter.Tendsto (fun τ : UpperHalfPlane =>
    ‖ModularForm.discriminant τ‖ * Real.exp (2 * Real.pi * τ.im))
    UpperHalfPlane.atImInfty (nhds 1) := by
  have h := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.norm
  rw [norm_one] at h
  refine h.congr (fun τ => ?_)
  rw [ModularForm.discriminant_eq_q_prod, norm_mul, Function.Periodic.norm_qParam]
  simp only [UpperHalfPlane.coe_im, div_one]
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  ring_nf
  simp

theorem tendsto_im : Filter.Tendsto (fun τ : UpperHalfPlane => τ.im)
    UpperHalfPlane.atImInfty Filter.atTop :=
  Filter.tendsto_comap

theorem log_lim : Filter.Tendsto (fun τ : UpperHalfPlane =>
    hFinfty τ - 2 * Real.pi * τ.im / 12 + (1 / 2) * Real.log τ.im)
    UpperHalfPlane.atImInfty (nhds 0) := by
  have h := (prod_lim.log one_ne_zero).const_mul (-(1 / 12) : ℝ)
  rw [Real.log_one, mul_zero] at h
  refine h.congr (fun τ => ?_)
  have hD : ‖ModularForm.discriminant τ‖ ≠ 0 :=
    (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)).ne'
  have hy : τ.im ^ 6 ≠ 0 := (pow_pos τ.im_pos 6).ne'
  rw [hFinfty, faltingsMetric, Real.log_mul hD hy, Real.log_mul hD (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow]
  push_cast
  ring

end O259W316771

open O259W316771 in
theorem OMA.solution : type_of% @OMA.S_mo_316771.main := by
  refine ⟨fm_inv, fm_pos, prod_lim, log_lim, ?_⟩
  intro C
  have h1 := log_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have h2 := (Real.tendsto_log_atTop.comp tendsto_im).eventually_gt_atTop (2 * (C + 1))
  filter_upwards [h1, h2] with τ h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt] at h1
  simp only [Function.comp_apply] at h2
  have := neg_le_abs (hFinfty τ - 2 * Real.pi * τ.im / 12)
  linarith [h1.1, h1.2]
