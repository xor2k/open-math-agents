import OMAStatements.S_mo_215575

open OMA.S_mo_215575

-- adapted from `kz286` in BrennanConjecture.brennan_universalSpectrumBounded.lean
private lemma realLinear_apply (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [Complex.real_smul]

private lemma wirtinger_apply (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = (1 / 2 : ℂ) * (L 1 - Complex.I * L Complex.I) * w +
      (1 / 2 : ℂ) * (L 1 + Complex.I * L Complex.I) * star w := by
  have hstar : star w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [realLinear_apply L w, hstar]
  conv_rhs =>
    enter [1, 2]
    rw [← Complex.re_add_im w]
  linear_combination (w.im : ℂ) * L Complex.I * Complex.I_mul_I

theorem OMA.solution : type_of% @OMA.S_mo_215575.main := by
  intro f φ z hf hφ hI hφne hfzne
  let a := fderiv ℝ φ z 1
  let p := fz f (φ z)
  let q := fbarz f (φ z)
  have hφI : fderiv ℝ φ z Complex.I = Complex.I * a := by
    simpa only [mul_one] using hI 1
  have hcomp (w : ℂ) :
      fderiv ℝ (f ∘ φ) z w = p * fderiv ℝ φ z w + q * star (fderiv ℝ φ z w) := by
    rw [fderiv_comp z hf hφ, ContinuousLinearMap.comp_apply]
    exact wirtinger_apply (fderiv ℝ f (φ z)) (fderiv ℝ φ z w)
  have hcomp₁ : fderiv ℝ (f ∘ φ) z 1 = p * a + q * star a := hcomp 1
  have hcompI : fderiv ℝ (f ∘ φ) z Complex.I = Complex.I * (p * a - q * star a) := by
    rw [hcomp, hφI, star_mul', show star Complex.I = -Complex.I from Complex.conj_I]
    ring
  have hp : fz (f ∘ φ) z = p * a := by
    unfold fz
    rw [hcomp₁, hcompI, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    ring
  have hq : fbarz (f ∘ φ) z = q * star a := by
    unfold fbarz
    rw [hcomp₁, hcompI, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
    ring
  change fbarz (f ∘ φ) z / fz (f ∘ φ) z = q / p * star a / a
  rw [hq, hp]
  have ha : a ≠ 0 := hφne
  have hpne : p ≠ 0 := hfzne
  field_simp
