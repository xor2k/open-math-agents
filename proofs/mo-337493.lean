import OMAStatements.S_mo_337493

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_337493.main := by
  intro U curve orientation hU hcurve htan hori
  let T : ℝ × ℝ → ℂ := OMA.S_mo_337493.tangent curve
  let e₁ : ℝ × ℝ → ℂ := fun q => (‖T q‖⁻¹ : ℝ) • T q
  let e₂ : ℝ × ℝ → ℂ := fun q => orientation • (Complex.I * e₁ q)
  have hT_smooth : ContDiffOn ℝ ∞ T U := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    have hq_cd : ContDiffAt ℝ ∞ curve q := hcurve.contDiffAt (hU.mem_nhds hq)
    exact (hq_cd.fderiv_right (by simp)).clm_apply contDiffAt_const
  have he₁_smooth : ContDiffOn ℝ ∞ e₁ U := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    have hTq : T q ≠ 0 := htan q hq
    have hT_at : ContDiffAt ℝ ∞ T q := hT_smooth.contDiffAt (hU.mem_nhds hq)
    have hnorm : ContDiffAt ℝ ∞ (fun x => ‖T x‖) q := hT_at.norm ℝ hTq
    have hinv : ContDiffAt ℝ ∞ (fun x => ‖T x‖⁻¹) q := hnorm.inv (norm_ne_zero_iff.mpr hTq)
    exact hinv.smul hT_at
  have he₂_smooth : ContDiffOn ℝ ∞ e₂ U :=
    (contDiffOn_const (c := orientation)).smul ((contDiffOn_const (c := Complex.I)).mul he₁_smooth)
  refine ⟨e₁, e₂, he₁_smooth, he₂_smooth, ?_, ?_⟩
  · intro q hq
    have hTq : T q ≠ 0 := htan q hq
    have hnorm_pos : ‖T q‖ ≠ 0 := norm_ne_zero_iff.mpr hTq
    have he₁_norm : ‖e₁ q‖ = 1 := by
      show ‖(‖T q‖⁻¹ : ℝ) • T q‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm_pos]
    have hori_abs : |orientation| = 1 := by
      rcases hori with rfl | rfl <;> norm_num
    have he₂_norm : ‖e₂ q‖ = 1 := by
      show ‖orientation • (Complex.I * e₁ q)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, hori_abs, one_mul, norm_mul, Complex.norm_I, one_mul, he₁_norm]
    have hinner : inner ℝ (e₁ q) (e₂ q) = 0 := by
      have h1 : e₂ q = orientation • (Complex.I * e₁ q) := rfl
      rw [h1, inner_smul_right]
      have hI : inner ℝ (e₁ q) (Complex.I * e₁ q) = 0 := by
        rw [Complex.inner]
        simp [Complex.mul_re, Complex.mul_im]
        ring
      rw [hI, mul_zero]
    have hsmul : ‖T q‖ • e₁ q = T q := by
      have h1 : e₁ q = (‖T q‖⁻¹ : ℝ) • T q := rfl
      rw [h1, smul_smul, mul_inv_cancel₀ hnorm_pos, one_smul]
    exact ⟨he₁_norm, he₂_norm, hinner, hsmul, rfl⟩
  · intro f₁ f₂ hf
    have hf₁_eq : ∀ q ∈ U, f₁ q = e₁ q := by
      intro q hq
      obtain ⟨_, _, _, hsmul, _⟩ := hf q hq
      have hnorm_pos : ‖T q‖ ≠ 0 := norm_ne_zero_iff.mpr (htan q hq)
      have h1 : e₁ q = (‖T q‖⁻¹ : ℝ) • T q := rfl
      have hsmul' : ‖T q‖ • f₁ q = T q := hsmul
      rw [h1]
      nth_rw 2 [← hsmul']
      rw [smul_smul, inv_mul_cancel₀ hnorm_pos, one_smul]
    refine ⟨hf₁_eq, ?_⟩
    intro q hq
    obtain ⟨_, _, _, _, heq⟩ := hf q hq
    have h2 : e₂ q = orientation • (Complex.I * e₁ q) := rfl
    rw [heq, hf₁_eq q hq, h2]
