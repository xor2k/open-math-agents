import OMAStatements.S_mo_14658

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb hfst hsnd hspread
  have moments_of_map_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) (h : μ.map f = ν.map f) :
      (∫ p, f p ∂μ) = (∫ p, f p ∂ν) ∧ Var[f; μ] = Var[f; ν] := by
    constructor
    · calc
        (∫ p, f p ∂μ) = ∫ x : ℝ, x ∂(μ.map f) :=
          (integral_map (f := id) hf.aemeasurable measurable_id.aestronglyMeasurable).symm
        _ = ∫ x : ℝ, x ∂(ν.map f) := by rw [h]
        _ = ∫ p, f p ∂ν :=
          integral_map (f := id) hf.aemeasurable measurable_id.aestronglyMeasurable
    · calc
        Var[f; μ] = Var[id; μ.map f] :=
          (variance_map (X := id) measurable_id.aemeasurable hf.aemeasurable).symm
        _ = Var[id; ν.map f] := by rw [h]
        _ = Var[f; ν] := variance_map (X := id) measurable_id.aemeasurable hf.aemeasurable
  obtain ⟨hmfst, hvfst⟩ := moments_of_map_eq measurable_fst hfst
  obtain ⟨hmsnd, hvsnd⟩ := moments_of_map_eq measurable_snd hsnd
  have hvspread := (moments_of_map_eq (by fun_prop) hspread).2
  have fst_memLp (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] :
      MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ρ :=
    IsGaussian.memLp_dual ρ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by simp)
  have snd_memLp (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] :
      MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ρ :=
    IsGaussian.memLp_dual ρ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by simp)
  have variance_linear (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] (u v : ℝ) :
      Var[fun p ↦ u * p.1 + v * p.2; ρ] =
        u ^ 2 * Var[Prod.fst; ρ] + (2 * u * v) * cov[Prod.fst, Prod.snd; ρ] +
          v ^ 2 * Var[Prod.snd; ρ] := by
    rw [variance_fun_add ((fst_memLp ρ).const_mul u) ((snd_memLp ρ).const_mul v),
      variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right]
    ring
  rw [variance_linear μ, variance_linear ν, hvfst, hvsnd] at hvspread
  have hcov : cov[Prod.fst, Prod.snd; μ] = cov[Prod.fst, Prod.snd; ν] :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb)
      (add_left_cancel (add_right_cancel hvspread))
  have mean_linear (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] (u v : ℝ) :
      (∫ p : ℝ × ℝ, u * p.1 + v * p.2 ∂ρ) =
        u * (∫ p : ℝ × ℝ, p.1 ∂ρ) + v * (∫ p : ℝ × ℝ, p.2 ∂ρ) := by
    have hf := (fst_memLp ρ).integrable (by norm_num)
    have hg := (snd_memLp ρ).integrable (by norm_num)
    rw [integral_add (hf.const_mul u) (hg.const_mul v), integral_const_mul, integral_const_mul]
  apply Measure.ext_of_charFunDual
  funext L
  have hL : (L : ℝ × ℝ → ℝ) = fun p ↦ L (1, 0) * p.1 + L (0, 1) * p.2 := by
    funext p
    have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    calc
      L p = L (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg L hp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, mul_comm]
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, hL,
    integral_complex_ofReal, integral_complex_ofReal,
    mean_linear μ, mean_linear ν, variance_linear μ, variance_linear ν,
    hmfst, hmsnd, hvfst, hvsnd, hcov]
