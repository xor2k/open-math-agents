import OMAStatements.S_mo_292598

open OMA.S_mo_292598

namespace OMA.Mo292598

noncomputable def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma wave_re (t : ℝ) : (wave t).re = Real.cos t := by
  exact Complex.exp_ofReal_mul_I_re t

lemma wave_im (t : ℝ) : (wave t).im = Real.sin t := by
  exact Complex.exp_ofReal_mul_I_im t

lemma wave_add (s t : ℝ) : wave (s + t) = wave s * wave t := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_pi : wave Real.pi = -1 := by
  apply Complex.ext <;> simp [wave_re, wave_im]

lemma wave_deriv (k t : ℝ) :
    HasDerivAt (fun x : ℝ => wave (k * x)) ((k : ℂ) * Complex.I * wave (k * t)) t := by
  have h : HasDerivAt (fun x : ℝ => ((k * x : ℝ) : ℂ) * Complex.I)
      ((k : ℂ) * Complex.I) t := by
    simpa using (((hasDerivAt_id t).const_mul k).ofReal_comp.mul_const Complex.I)
  simpa only [wave, mul_comm] using h.cexp

noncomputable def jets (n : ℕ) (t : ℝ) : ℂ :=
  ((3 : ℂ)⁻¹ * Complex.I ^ n) *
    (wave t + ((2 * (3 : ℝ) ^ n : ℝ) : ℂ) * wave (3 * t))

noncomputable def curve : ℝ → ℂ := jets 0

lemma jets_deriv (n : ℕ) (t : ℝ) : HasDerivAt (jets n) (jets (n + 1) t) t := by
  have h₁ : HasDerivAt wave (Complex.I * wave t) t := by
    simpa using wave_deriv 1 t
  convert (h₁.add ((wave_deriv 3 t).const_mul
      ((2 * (3 : ℝ) ^ n : ℝ) : ℂ))).const_mul
      ((3 : ℂ)⁻¹ * Complex.I ^ n) using 1 <;> try rfl
  simp only [jets, pow_succ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

lemma jets_smooth (m : ℕ) (n : ℕ) : ContDiff ℝ m (jets n) := by
  induction m generalizing n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (jets_deriv n t).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have h : deriv (jets n) = jets (n + 1) := funext fun t => (jets_deriv n t).deriv
    exact ⟨fun t => (jets_deriv n t).differentiableAt, by simp, h ▸ ih (n + 1)⟩

lemma curve_jets (n : ℕ) : iteratedDeriv n curve = jets n := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun t => (jets_deriv n t).deriv

lemma curve_formula (t : ℝ) : curve t = (3 : ℂ)⁻¹ * (wave t + 2 * wave (3 * t)) := by
  simp [curve, jets]

lemma curve_re (t : ℝ) : (curve t).re = (Real.cos t + 2 * Real.cos (3 * t)) / 3 := by
  rw [curve_formula]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq,
    wave_re, wave_im]
  ring

lemma curve_im (t : ℝ) : (curve t).im = (Real.sin t + 2 * Real.sin (3 * t)) / 3 := by
  rw [curve_formula]
  norm_num [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq,
    wave_re, wave_im]
  ring

lemma curve_anti (t : ℝ) : curve (t + Real.pi) = -curve t := by
  have h : 3 * (t + Real.pi) = ((3 * t + Real.pi) + Real.pi) + Real.pi := by ring
  simp only [curve_formula, h, wave_add, wave_pi]
  ring

def det (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma det_mul (a z w : ℂ) : det (a * z) (a * w) = Complex.normSq a * det z w := by
  simp only [det, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

lemma jets_factor (n : ℕ) (t : ℝ) :
    jets (n + 1) t = ((3 : ℂ)⁻¹ * Complex.I ^ n) *
      (Complex.I * (wave t + ((3 * (2 * (3 : ℝ) ^ n) : ℝ) : ℂ) * wave (3 * t))) := by
  simp only [jets, pow_succ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

lemma det_wave (a t : ℝ) :
    det (wave t + (a : ℂ) * wave (3 * t))
      (Complex.I * (wave t + ((3 * a : ℝ) : ℂ) * wave (3 * t))) =
        1 + 3 * a ^ 2 + 4 * a * Real.cos (t - 3 * t) := by
  simp only [det, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_mul, Complex.I_re, Complex.I_im,
    wave_re, wave_im, Real.cos_sub]
  have h₁ := Real.sin_sq_add_cos_sq t
  have h₃ := Real.sin_sq_add_cos_sq (3 * t)
  ring_nf at h₁ h₃ ⊢
  linear_combination h₁ + 3 * a ^ 2 * h₃

lemma jets_pos (n : ℕ) (t : ℝ) : 0 < det (jets n t) (jets (n + 1) t) := by
  rw [jets_factor]
  change 0 < det
    (((3 : ℂ)⁻¹ * Complex.I ^ n) * (wave t + ((2 * (3 : ℝ) ^ n : ℝ) : ℂ) * wave (3 * t))) _
  rw [det_mul, det_wave]
  apply mul_pos
  · exact Complex.normSq_pos.mpr (mul_ne_zero (inv_ne_zero (by norm_num)) (pow_ne_zero _ Complex.I_ne_zero))
  · let a : ℝ := 2 * (3 : ℝ) ^ n
    change 0 < 1 + 3 * a ^ 2 + 4 * a * Real.cos (t - 3 * t)
    have ha : 1 < a := by
      have hp : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      dsimp [a]
      linarith
    have h₁ := mul_pos (sub_pos.mpr ha) (show 0 < 3 * a - 1 by linarith)
    have h₂ := mul_nonneg (show 0 ≤ 4 * a by linarith) (show 0 ≤ Real.cos (t - 3 * t) + 1 by
      linarith [Real.neg_one_le_cos (t - 3 * t)])
    nlinarith only [h₁, h₂]

lemma curve_not_ellipse : ¬ IsEllipse (Set.range curve) := by
  rintro ⟨c, d, A, B, C, _, hAC, hE⟩
  have h (t : ℝ) :
      A * ((curve t).re - c) ^ 2 + 2 * B * ((curve t).re - c) * ((curve t).im - d) +
        C * ((curve t).im - d) ^ 2 = 1 := by
    have ht : curve t ∈ Set.range curve := ⟨t, rfl⟩
    rwa [hE] at ht
  have hneg (t : ℝ) :
      A * (-(curve t).re - c) ^ 2 + 2 * B * (-(curve t).re - c) * (-(curve t).im - d) +
        C * (-(curve t).im - d) ^ 2 = 1 := by
    simpa only [curve_anti, Complex.neg_re, Complex.neg_im] using h (t + Real.pi)
  have hzre : (curve 0).re = 1 := by norm_num [curve_re]
  have hzim : (curve 0).im = 0 := by norm_num [curve_im]
  have htrig : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  have hpre : (curve (Real.pi / 2)).re = 0 := by
    norm_num [curve_re, htrig, Real.cos_add_pi]
  have hpim : (curve (Real.pi / 2)).im = -(1 / 3 : ℝ) := by
    norm_num [curve_im, htrig, Real.sin_add_pi]
  have e₁ := h 0
  have e₂ := hneg 0
  have e₃ := h (Real.pi / 2)
  have e₄ := hneg (Real.pi / 2)
  rw [hzre, hzim] at e₁ e₂
  rw [hpre, hpim] at e₃ e₄
  have hcd₁ : A * c + B * d = 0 := by linear_combination (e₂ - e₁) / 4
  have hcd₂ : B * c + C * d = 0 := by linear_combination (e₃ - e₄) * (3 / 4)
  have hc : c = 0 := by
    have hh : (A * C - B ^ 2) * c = 0 := by linear_combination C * hcd₁ - B * hcd₂
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hAC)
  have hd : d = 0 := by
    have hh : (A * C - B ^ 2) * d = 0 := by linear_combination A * hcd₂ - B * hcd₁
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hAC)
  have hAval : A = 1 := by simpa [hc, hd] using e₁
  have hCval : C = 9 := by rw [hc, hd] at e₃; nlinarith only [e₃]
  have hrefre (t : ℝ) : (curve (-t)).re = (curve t).re := by
    simp [curve_re, Real.cos_neg]
  have hrefim (t : ℝ) : (curve (-t)).im = -(curve t).im := by
    simp [curve_im, Real.sin_neg]
    ring
  have hy : (curve (Real.pi / 6)).im = 5 / 6 := by
    have ht : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
    norm_num [curve_im, ht, Real.sin_pi_div_six]
  have ep := h (Real.pi / 6)
  have en := h (-(Real.pi / 6))
  rw [hrefre, hrefim] at en
  rw [hc, hd, hAval, hCval, hy] at ep en
  nlinarith only [ep, en, sq_nonneg (curve (Real.pi / 6)).re]

end OMA.Mo292598

open OMA.Mo292598

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292598.main) := by
  intro h
  apply curve_not_ellipse
  refine h curve (fun n => jets_smooth n 0) ?_ ?_ curve_anti ?_
  · intro t
    rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring]
    rw [curve_anti, curve_anti, neg_neg]
  · apply Complex.ext <;> norm_num [curve_re, curve_im]
  · intro n t
    rw [curve_jets, curve_jets]
    exact jets_pos n t
