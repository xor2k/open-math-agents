import OMAStatements.S_mo_240194

namespace OMA.S_mo_240194.Proof

open Set
open scoped ContDiff

private noncomputable def phase (x : ℝ) : ℝ :=
  (-Real.pi / 2) * Real.smoothTransition (2 * x - 1 / 2)

private noncomputable def intervalGauge (x : ℝ) : ℂ :=
  Complex.exp (↑(phase x) * Complex.I)

private lemma gauge_left {x : ℝ} (hx : x ≤ 1 / 4) : intervalGauge x = 1 := by
  have h : 2 * x - 1 / 2 ≤ 0 := by linarith
  unfold intervalGauge phase
  rw [Real.smoothTransition.zero_iff_nonpos.mpr h, mul_zero]
  simp

private lemma gauge_right {x : ℝ} (hx : 3 / 4 ≤ x) : intervalGauge x = -Complex.I := by
  have h : 1 ≤ 2 * x - 1 / 2 := by linarith
  unfold intervalGauge phase
  rw [Real.smoothTransition.one_of_one_le h, mul_one]
  have he : (↑(-Real.pi / 2) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma contDiff_intervalGauge : ContDiff ℝ ∞ intervalGauge := by
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ => 2 * x - 1 / 2) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have h₂ : ContDiff ℝ ∞ phase :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp h₁)
  have h₃ : ContDiff ℝ ∞ (fun x : ℝ => (↑(phase x) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const
  exact Complex.contDiff_exp.comp h₃

private lemma cauchyData_iff (v : ℂ × ℂ) :
    v ∈ cauchyData ↔ v.1 = v.2 := by
  constructor
  · rintro ⟨f, hf, hdirac, rfl⟩
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hfderiv : ∀ x ∈ Icc (0 : ℝ) 1, fderivWithin ℝ f (Icc 0 1) x = 0 := by
      intro x hx
      have hd : deriv f x = 0 :=
        (mul_eq_zero.mp (hdirac x hx)).resolve_left Complex.I_ne_zero
      have h₁ : HasDerivAt f 0 x := hd ▸ (hdiff x).hasDerivAt
      have h₂ : HasFDerivAt (𝕜 := ℝ) f 0 x := by
        simpa using h₁.hasFDerivAt
      exact h₂.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc (by norm_num) x hx)
    change f 0 = f 1
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      hdiff.differentiableOn hfderiv (by norm_num) (by norm_num)
  · intro hv
    refine ⟨fun _ => v.1, contDiff_const, ?_, Prod.ext rfl hv⟩
    intro x _
    simp [intervalDirac]

end OMA.S_mo_240194.Proof

open OMA.S_mo_240194 OMA.S_mo_240194.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  have h₀ : intervalGauge 0 = 1 := gauge_left (by norm_num)
  have h₁ : intervalGauge 1 = -Complex.I := gauge_right (by norm_num)
  refine ⟨intervalGauge, -Complex.I, 1, -1, contDiff_intervalGauge, ?_, ?_,
    by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro x
    exact Complex.norm_exp_ofReal_mul_I (phase x)
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩
    · intro x hx
      exact (gauge_left hx.2).trans h₀.symm
    · intro x hx
      exact (gauge_right (by linarith [hx.1])).trans h₁.symm
  · intro v
    rw [cauchyData_iff]
    constructor
    · intro h
      have he := congr_arg Prod.fst h
      simp only [graphProjection, star_one, one_mul] at he
      linear_combination -2 * he
    · intro h
      apply Prod.ext <;> simp [graphProjection, h] <;> ring
  · intro v
    apply Prod.ext <;> simp [graphProjection, boundaryAction, h₀, h₁] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · unfold tripleIndex
    have hₚ : (-1 : ℂ) * star (-Complex.I) = -Complex.I := by simp
    rw [hₚ, star_one, mul_one, mul_one, Complex.arg_neg_I, Complex.arg_neg_one]
    apply div_ne_zero
    · linarith [Real.pi_pos]
    · positivity
