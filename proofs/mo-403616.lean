import OMAStatements.S_mo_403616

open MeasureTheory Set Filter Polynomial
open scoped Real FourierTransform ENNReal Topology SchwartzMap InnerProductSpace

namespace OMA.S_mo_403616

noncomputable section

private def lagCoeff (p a k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (Nat.choose (p + a) (p - k) : ℝ) / (k.factorial : ℝ)

private def lag (p a : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (p + 1), monomial k (lagCoeff p a k)

private lemma lag_eval (p a : ℕ) (x : ℝ) : (lag p a).eval x = genLaguerre p a x := by
  simp only [lag, genLaguerre, eval_finsetSum, eval_monomial, lagCoeff]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma lag_coeff (p a k : ℕ) :
    (lag p a).coeff k = if k ≤ p then lagCoeff p a k else 0 := by
  classical
  simp [lag, coeff_monomial, Finset.sum_ite_eq']

private def radial (p : ℕ) (r : ℝ) : ℝ :=
  r * ((lag p 1).eval (r ^ 2) * Real.exp (-(r ^ 2) / 2))

private def radialDeriv (p : ℕ) (r : ℝ) : ℝ :=
  ((1 - r ^ 2) * (lag p 1).eval (r ^ 2) +
    2 * r ^ 2 * (lag p 1).derivative.eval (r ^ 2)) * Real.exp (-(r ^ 2) / 2)

private lemma hasDerivAt_radial (p : ℕ) (r : ℝ) :
    HasDerivAt (radial p) (radialDeriv p r) r := by
  unfold radial radialDeriv
  have hr := (hasDerivAt_id r).pow 2
  have hp := ((lag p 1).hasDerivAt (r ^ 2)).comp r hr
  have he := (hr.neg.div_const 2).exp
  convert (hasDerivAt_id r).mul (hp.mul he) using 1 <;> try rfl
  simp
  ring

private def hankel (p : ℕ) (q : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), besselJ0 (q * r) * radial p r * r

/-- The planar Fourier character in the normalization with frequency factor `2π`. -/
private def phase (w z : ℂ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ⟪z, w⟫_ℝ) : ℂ) * Complex.I)

private lemma integrable_phase_mul {f : ℂ → ℂ} (hf : Integrable f) (w : ℂ) :
    Integrable (fun z => phase w z * f z) := by
  have hc : Continuous (phase w) := by unfold phase; fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with z
  change ‖phase w z * f z‖ ≤ ‖f z‖
  rw [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_ae_toLp {f : ℂ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] ((𝓕 (h₂.toLp f) : Lp (α := ℂ) ℂ 2) : ℂ → ℂ) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E := ℂ)).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hg'
  have hgs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  let φ : 𝓢(ℂ, ℂ) := hgs.toSchwartzMap (by fun_prop)
  have hd := congrArg (fun T : 𝓢'(ℂ, ℂ) => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
  calc
    (∫ x, g x • (𝓕 f) x) = ∫ x, (𝓕 f) x * φ x := by
      congr 1
      funext x
      change g x • (𝓕 f) x = (𝓕 f) x * (g x : ℂ)
      rw [Complex.real_smul, mul_comm]
    _ = ∫ x, f x * 𝓕 (φ : ℂ → ℂ) x := by
      have hflip : (innerₛₗ ℝ (E := ℂ)).flip = innerₛₗ ℝ := flip_innerₗ ℂ
      have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
        (innerSL ℝ (E := ℂ)).continuous₂ h₁ (φ.integrable (μ := volume))
      rw [hflip] at h
      exact h
    _ = ∫ x, (𝓕 φ) x • h₂.toLp f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      change f x * 𝓕 (φ : ℂ → ℂ) x = 𝓕 (φ : ℂ → ℂ) x * h₂.toLp f x
      rw [hx, mul_comm]
    _ = _ := by
      rw [hd]
      rfl

private lemma integral_sq_fourier {f : ℂ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫ w, ‖(𝓕 f) w‖ ^ 2) = ∫ z, ‖f z‖ ^ 2 := by
  have hl (g : Lp (α := ℂ) ℂ 2) : (∫ z, ‖g z‖ ^ 2) = ‖g‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ]
    change _ = (∫ z, ⟪g z, g z⟫_ℂ).re
    have h := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) g g)
    change (∫ z : ℂ, (⟪g z, g z⟫_ℂ).re) = (∫ z : ℂ, ⟪g z, g z⟫_ℂ).re at h
    rw [← h]
    simp only [inner_self_eq_norm_sq_to_K]
    apply integral_congr_ae
    filter_upwards with z
    dsimp
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  calc
    (∫ w, ‖(𝓕 f) w‖ ^ 2) = ∫ w, ‖(𝓕 (h₂.toLp f)) w‖ ^ 2 :=
      integral_congr_ae ((fourier_ae_toLp h₁ h₂).mono fun w hw => by dsimp; rw [hw])
    _ = ∫ w, ‖(h₂.toLp f) w‖ ^ 2 := by rw [hl, hl, Lp.norm_fourier_eq]
    _ = ∫ z, ‖f z‖ ^ 2 :=
      integral_congr_ae (h₂.coeFn_toLp.mono fun w hw => by dsimp; rw [hw])

private lemma angular_bessel (q : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
        Complex.exp ((↑(-q * Real.sin θ) : ℂ) * Complex.I)) =
      (↑(2 * Real.pi * besselJ0 q) : ℂ) := by
  let F : ℝ → ℂ := fun θ => Complex.exp ((↑(-q * Real.sin θ) : ℂ) * Complex.I)
  have hc : Continuous F := by unfold F; fun_prop
  have hi : IntegrableOn F (Ioo (-Real.pi) Real.pi) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hper : Function.Periodic (fun θ => Real.cos (q * Real.sin θ)) (2 * Real.pi) :=
    fun θ => by dsimp; rw [Real.sin_periodic θ]
  have hp : (∫ θ in Ioo (-Real.pi) Real.pi, Real.cos (q * Real.sin θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (q * Real.sin θ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper.intervalIntegral_add_eq (-Real.pi) 0
  apply Complex.ext
  · change (∫ θ in Ioo (-Real.pi) Real.pi, F θ).re = _
    have h := Complex.reCLM.integral_comp_comm hi
    change (∫ θ in Ioo (-Real.pi) Real.pi, (F θ).re) =
      (∫ θ in Ioo (-Real.pi) Real.pi, F θ).re at h
    rw [← h]
    simp only [F, Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg, Complex.ofReal_re]
    rw [hp, besselJ0]
    field_simp [Real.pi_ne_zero]
  · change (∫ θ in Ioo (-Real.pi) Real.pi, F θ).im = _
    have h := Complex.imCLM.integral_comp_comm hi
    change (∫ θ in Ioo (-Real.pi) Real.pi, (F θ).im) =
      (∫ θ in Ioo (-Real.pi) Real.pi, F θ).im at h
    rw [← h]
    simp only [F, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hs := intervalIntegral.integral_comp_neg
      (a := -Real.pi) (b := Real.pi) (f := fun θ => Real.sin (-q * Real.sin θ))
    simp only [neg_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg] at hs
    linarith

private def radialLift (p : ℕ) (z : ℂ) : ℂ := ↑(radial p ‖z‖)

private def radialLiftPartial (p : ℕ) (z : ℂ) : ℂ := ↑(radialDeriv p ‖z‖ * (z.re / ‖z‖))

private def energyPoly (p : ℕ) : Polynomial ℝ :=
  (1 - X) * lag p 1 + C 2 * X * (lag p 1).derivative

private lemma radialDeriv_poly (p : ℕ) (r : ℝ) :
    radialDeriv p r = (energyPoly p).eval (r ^ 2) * Real.exp (-(r ^ 2) / 2) := by
  simp [radialDeriv, energyPoly]

private lemma integrable_gaussPoly (P : Polynomial ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r => P.eval r * Real.exp (-b * r ^ 2)) (Ioi 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa [Pi.add_def, add_mul] using hP.add hQ
  | monomial n c =>
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb
      (s := (n : ℝ)) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n))
    simpa only [IntegrableOn, eval_monomial, Real.rpow_natCast, mul_assoc] using h.const_mul c

private lemma integrable_radial_weight (p : ℕ) :
    IntegrableOn (fun r => r * radial p r) (Ioi 0) := by
  convert integrable_gaussPoly (X ^ 2 * (lag p 1).comp (X ^ 2)) (show (0 : ℝ) < 1 / 2 by norm_num)
    using 2 with r
  simp [radial, eval_comp]
  ring_nf

private lemma integrable_radialDeriv_weight (p : ℕ) :
    IntegrableOn (fun r => r * radialDeriv p r) (Ioi 0) := by
  convert integrable_gaussPoly (X * (energyPoly p).comp (X ^ 2)) (show (0 : ℝ) < 1 / 2 by norm_num)
    using 2 with r
  rw [radialDeriv_poly]
  simp [eval_comp]
  ring_nf

private lemma integrable_radialDeriv_sq_weight (p : ℕ) :
    IntegrableOn (fun r => r * radialDeriv p r ^ 2) (Ioi 0) := by
  convert integrable_gaussPoly (X * ((energyPoly p).comp (X ^ 2)) ^ 2) (show (0 : ℝ) < 1 by norm_num)
    using 2 with r
  rw [radialDeriv_poly, mul_pow, ← Real.exp_nat_mul]
  simp [eval_comp]
  ring_nf

private lemma integrable_of_radial_bound {f : ℂ → ℂ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) (hi : IntegrableOn (fun r => r * g r) (Ioi 0))
    (hb : ∀ z, ‖f z‖ ≤ |g ‖z‖|) : Integrable f := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← Complex.lintegral_comp_polarCoord_symm]
  have hfi := hi.2
  rw [hasFiniteIntegral_iff_norm] at hfi
  have hm : Measurable (fun r => ENNReal.ofReal ‖r * g r‖) :=
    (measurable_id.mul hg).norm.ennreal_ofReal
  calc
    _ ≤ ∫⁻ q : ℝ × ℝ in polarCoord.target, ENNReal.ofReal ‖q.1 * g q.1‖ := by
      apply setLIntegral_mono_ae' polarCoord.open_target.measurableSet
      filter_upwards with q hq
      have hq0 : 0 < q.1 := hq.1
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hq0,
        ← ENNReal.ofReal_mul hq0.le]
      apply ENNReal.ofReal_le_ofReal
      gcongr
      simpa [Complex.norm_polarCoord_symm, abs_of_pos hq0] using hb (Complex.polarCoord.symm q)
    _ = (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖r * g r‖) *
          volume (Ioo (-Real.pi) Real.pi) := by
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa using
        (lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
          (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
          (f := fun r => ENNReal.ofReal ‖r * g r‖) (g := fun _ => 1)
          hm.aemeasurable measurable_const.aemeasurable)
    _ < ∞ := ENNReal.mul_lt_top hfi (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

private lemma integrable_plane (p : ℕ) :
    Integrable (radialLift p) ∧ Integrable (radialLiftPartial p) ∧ MemLp (radialLiftPartial p) 2 := by
  have hmR : Measurable (radial p) := by unfold radial; fun_prop
  have hmD : Measurable (radialDeriv p) := by unfold radialDeriv; fun_prop
  have hm : Measurable (radialLiftPartial p) := by unfold radialLiftPartial; fun_prop
  have hb (z : ℂ) : ‖radialLiftPartial p z‖ ≤ |radialDeriv p ‖z‖| := by
    have hr : |z.re / ‖z‖| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (norm_nonneg z)]
      by_cases hz : z = 0
      · simp [hz]
      · apply (div_le_iff₀ (norm_pos_iff.mpr hz)).2
        simpa using Complex.abs_re_le_norm z
    simpa only [radialLiftPartial, Complex.norm_real, Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg (radialDeriv p ‖z‖)) hr
  refine ⟨integrable_of_radial_bound (by unfold radialLift; fun_prop)
    hmR (integrable_radial_weight p) (by simp [radialLift, Complex.norm_real, Real.norm_eq_abs]),
    integrable_of_radial_bound hm hmD (integrable_radialDeriv_weight p) hb, ?_⟩
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have hh : Integrable (fun z : ℂ => (↑(‖radialLiftPartial p z‖ ^ 2) : ℂ)) :=
    integrable_of_radial_bound (by fun_prop) (hmD.pow_const 2) (integrable_radialDeriv_sq_weight p)
      (fun z => by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖radialLiftPartial p z‖),
          abs_pow]
        gcongr
        exact hb z)
  exact (Complex.reCLM.integrable_comp hh : _)

private lemma fourier_plane_axis (p : ℕ) (t : ℝ) :
    𝓕 (radialLift p) ((t : ℂ) * Complex.I) =
      (↑(2 * Real.pi * hankel p (2 * Real.pi * t)) : ℂ) := by
  rw [Real.fourier_eq', ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let F : ℝ × ℝ → ℂ := fun z =>
    (↑(z.1 * radial p z.1) : ℂ) *
      Complex.exp ((↑(-(2 * Real.pi * t * z.1) * Real.sin z.2) : ℂ) * Complex.I)
  have heq : EqOn (fun z => z.1 • (phase ((t : ℂ) * Complex.I) (Complex.polarCoord.symm z) *
      radialLift p (Complex.polarCoord.symm z))) F (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro z hz
    have hr : 0 < z.1 := hz.1
    have hin : ⟪Complex.polarCoord.symm z, (t : ℂ) * Complex.I⟫_ℝ =
        t * (z.1 * Real.sin z.2) := by
      simp [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sin_ofReal_re]
    change z.1 • (phase ((t : ℂ) * Complex.I) (Complex.polarCoord.symm z) *
      radialLift p (Complex.polarCoord.symm z)) = F z
    rw [phase, hin, radialLift, Complex.norm_polarCoord_symm, abs_of_pos hr]
    unfold F
    rw [show -2 * Real.pi * (t * (z.1 * Real.sin z.2)) =
      -(2 * Real.pi * t * z.1) * Real.sin z.2 by ring]
    push_cast
    simp [Complex.real_smul]
    ring
  change (∫ z in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    z.1 • (phase ((t : ℂ) * Complex.I) (Complex.polarCoord.symm z) *
      radialLift p (Complex.polarCoord.symm z))) = _
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) heq,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hi : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have h₁ := (integrable_radial_weight p).norm
    have h₂ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) :=
      continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    apply (h₁.mul_prod h₂).mono'
    · have hF : Continuous F := by unfold F radial; fun_prop
      exact hF.aestronglyMeasurable
    · filter_upwards with z
      change ‖(↑(z.1 * radial p z.1) : ℂ) *
        Complex.exp ((↑(-(2 * Real.pi * t * z.1) * Real.sin z.2) : ℂ) * Complex.I)‖ ≤
          ‖z.1 * radial p z.1‖ * 1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
  rw [integral_prod F hi]
  change (∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi,
    (↑(r * radial p r) : ℂ) *
      Complex.exp ((↑(-(2 * Real.pi * t * r) * Real.sin θ) : ℂ) * Complex.I)) = _
  simp_rw [integral_const_mul, angular_bessel, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, hankel, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  ring

private lemma fourier_plane (p : ℕ) (w : ℂ) :
    𝓕 (radialLift p) w = (↑(2 * Real.pi * hankel p (2 * Real.pi * ‖w‖)) : ℂ) := by
  by_cases hw : w = 0
  · simpa [hw] using fourier_plane_axis p 0
  let z : ℂ := (↑‖w‖ : ℂ) * Complex.I
  have hz : ‖z‖ = ‖w‖ := by simp [z]
  have hz0 : z ≠ 0 := by
    intro h
    apply hw
    apply norm_eq_zero.mp
    rw [← hz, h, norm_zero]
  let u : Circle := ⟨w / z, by
    change w / z ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, hz, div_self (norm_ne_zero_iff.mpr hw)]⟩
  have hu : _root_.rotation u z = w := by
    rw [_root_.rotation_apply]
    exact div_mul_cancel₀ w hz0
  have hcomp : radialLift p ∘ _root_.rotation u = radialLift p := by
    funext v
    change (↑(radial p ‖_root_.rotation u v‖) : ℂ) = _
    rw [(_root_.rotation u).norm_map]
    rfl
  calc
    𝓕 (radialLift p) w = 𝓕 (radialLift p ∘ _root_.rotation u) z := by
      rw [Real.fourier_comp_linearIsometry, hu]
    _ = _ := by rw [hcomp]; exact fourier_plane_axis p ‖w‖

private lemma hasDerivAt_radialLift (p : ℕ) (x y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => radialLift p ⟨t, y⟩) (radialLiftPartial p ⟨x, y⟩) x := by
  have h2 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hn (t : ℝ) : ‖(⟨t, y⟩ : ℂ)‖ = Real.sqrt (t ^ 2 + y ^ 2) := by
    simp [Complex.norm_def, Complex.normSq_apply, pow_two]
  have h := (Real.hasDerivAt_sqrt h2.ne').comp x
    (((hasDerivAt_id x).pow 2).add_const (y ^ 2))
  have h' := ((hasDerivAt_radial p (Real.sqrt (x ^ 2 + y ^ 2))).comp x h).ofReal_comp
  convert h' using 1
  · funext t
    simp [radialLift, hn]
  · simp only [radialLiftPartial, hn, Complex.ofReal_inj, Function.id_def, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
    field_simp

private lemma hasDerivAt_phase (w : ℂ) (x y : ℝ) :
    HasDerivAt (fun t => phase w ⟨t, y⟩)
      (-((↑(2 * Real.pi * w.re) : ℂ) * Complex.I) * phase w ⟨x, y⟩) x := by
  have h (t : ℝ) : ⟪(⟨t, y⟩ : ℂ), w⟫_ℝ = t * w.re + y * w.im := by
    simp [Complex.inner, Complex.mul_re]
    ring
  simp only [phase, h]
  have hd := (((((hasDerivAt_id x).mul_const w.re).add_const (y * w.im)).const_mul
    (-2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  convert hd using 1 <;> try rfl
  simp
  ring

private lemma fourier_radialLiftPartial (p : ℕ) (w : ℂ) :
    𝓕 (radialLiftPartial p) w =
      (↑(2 * Real.pi * w.re) : ℂ) * Complex.I * 𝓕 (radialLift p) w := by
  let k : ℂ := (↑(2 * Real.pi * w.re) : ℂ) * Complex.I
  let F : ℝ × ℝ → ℂ := fun z => phase w ⟨z.1, z.2⟩ * radialLift p ⟨z.1, z.2⟩
  let G : ℝ × ℝ → ℂ := fun z => phase w ⟨z.1, z.2⟩ * radialLiftPartial p ⟨z.1, z.2⟩
  have hiF : Integrable F ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp
      (integrable_phase_mul (integrable_plane p).1 w).aestronglyMeasurable).2
      (integrable_phase_mul (integrable_plane p).1 w)
  have hiG : Integrable G ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp
      (integrable_phase_mul (integrable_plane p).2.1 w).aestronglyMeasurable).2
      (integrable_phase_mul (integrable_plane p).2.1 w)
  rw [Real.fourier_eq', Real.fourier_eq']
  change (∫ z : ℂ, phase w z * radialLiftPartial p z) =
    k * ∫ z : ℂ, phase w z * radialLift p z
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
  change (∫ z, G z ∂(volume.prod volume)) = k * ∫ z, F z ∂(volume.prod volume)
  rw [integral_prod_symm G hiG, integral_prod_symm F hiF, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hiF.prod_left_ae, hiG.prod_left_ae, (volume : Measure ℝ).ae_ne 0]
    with y hF hG hy
  change (∫ x : ℝ, phase w ⟨x, y⟩ * radialLiftPartial p ⟨x, y⟩) =
    k * ∫ x : ℝ, phase w ⟨x, y⟩ * radialLift p ⟨x, y⟩
  have hk : Integrable (fun x : ℝ => (-k * phase w ⟨x, y⟩) * radialLift p ⟨x, y⟩) := by
    simpa only [F, ← mul_assoc] using hF.const_mul (-k)
  rw [integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hasDerivAt_phase w x y) (fun x _ => hasDerivAt_radialLift p x y hy)
    hG hk hF]
  simp_rw [mul_assoc, integral_const_mul, neg_mul, neg_neg]
  dsimp [k]
  ring

private lemma angular_cos_sq :
    (∫ θ in Ioo (-Real.pi) Real.pi, Real.cos θ ^ 2) = Real.pi := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_cos_sq]
  simp

-- adapted from `integral_planarLogMollifier` in erdos-1040.lean.
private lemma integral_polar_factor (f : ℂ → ℝ) (A B : ℝ → ℝ)
    (h : ∀ z ∈ polarCoord.target, z.1 * f (Complex.polarCoord.symm z) = A z.1 * B z.2) :
    (∫ z, f z) = (∫ r in Ioi (0 : ℝ), A r) * ∫ θ in Ioo (-Real.pi) Real.pi, B θ := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  exact (setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h).trans
    (setIntegral_prod_mul A B (Ioi 0) (Ioo (-Real.pi) Real.pi))

/-- The weighted Hankel energy equals the radial Dirichlet energy. -/
private lemma hankel_energy (p : ℕ) :
    (∫ q in Ioi (0 : ℝ), q ^ 3 * hankel p q ^ 2) =
      ∫ r in Ioi (0 : ℝ), r * radialDeriv p r ^ 2 := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hp := integral_sq_fourier (integrable_plane p).2.1 (integrable_plane p).2.2
  have hleft := integral_polar_factor (fun w => ‖𝓕 (radialLiftPartial p) w‖ ^ 2)
    (fun r => c * ((c * r) ^ 3 * hankel p (c * r) ^ 2)) (fun θ => Real.cos θ ^ 2)
    (by
      intro z hz
      have hr : 0 < z.1 := hz.1
      have hre : (Complex.polarCoord.symm z).re = z.1 * Real.cos z.2 := by
        simp only [Complex.polarCoord_symm_apply, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.I_re, mul_zero, zero_mul,
          sub_zero, add_zero]
      rw [fourier_radialLiftPartial, fourier_plane, Complex.norm_polarCoord_symm, abs_of_pos hr, hre]
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, abs_of_nonneg Real.pi_nonneg]
      dsimp [c]
      ring)
  have hright := integral_polar_factor (fun w => ‖radialLiftPartial p w‖ ^ 2)
    (fun r => r * radialDeriv p r ^ 2) (fun θ => Real.cos θ ^ 2)
    (by
      intro z hz
      have hr : 0 < z.1 := hz.1
      rw [radialLiftPartial, Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.polarCoord_symm_apply]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
        mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [hr.ne'])
  rw [angular_cos_sq, integral_const_mul, integral_comp_mul_left_Ioi (fun q => q ^ 3 * hankel p q ^ 2) 0 hc, mul_zero,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hleft
  rw [angular_cos_sq] at hright
  rw [hleft, hright] at hp
  exact mul_right_cancel₀ Real.pi_ne_zero hp

private def expPoly (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  P.eval x * Real.exp (-x)

private def expDeriv : Module.End ℝ (Polynomial ℝ) :=
  Polynomial.derivative - 1

private lemma hasDerivAt_expPoly (P : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (expPoly P) (expPoly (expDeriv P) x) x := by
  have h := (P.hasDerivAt x).mul ((hasDerivAt_id x).neg.exp)
  convert h using 1 <;> try rfl
  simp [expPoly, expDeriv, LinearMap.sub_apply, sub_mul]
  ring

private lemma integrable_expPoly (P : Polynomial ℝ) :
    IntegrableOn (expPoly P) (Ioi 0) := by
  unfold expPoly
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa [Pi.add_def, add_mul] using hP.add hQ
  | monomial n c =>
    have h := integrableOn_rpow_mul_exp_neg_rpow
      (s := (n : ℝ)) (p := 1) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n))
      (by norm_num : (0 : ℝ) < 1)
    simpa only [IntegrableOn, eval_monomial, Real.rpow_natCast, Real.rpow_one, mul_assoc]
      using h.const_mul c

private lemma tends_expPoly (P : Polynomial ℝ) :
    Tendsto (expPoly P) atTop (𝓝 0) := by
  unfold expPoly
  simpa [Real.exp_neg, div_eq_mul_inv] using P.tendsto_div_exp_atTop

private lemma moment_factorial (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), expPoly (X ^ n) x) = (n.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  simp [expPoly, Real.rpow_natCast, mul_comm]

private lemma expPoly_parts (P Q : Polynomial ℝ) (hP : P.eval 0 = 0) :
    (∫ x in Ioi (0 : ℝ), Q.eval x * expPoly (expDeriv P) x) =
      -∫ x in Ioi (0 : ℝ), Q.derivative.eval x * expPoly P x := by
  have hi (A B : Polynomial ℝ) :
      IntegrableOn (fun x => A.eval x * expPoly B x) (Ioi 0) := by
    have h := integrable_expPoly (A * B)
    unfold expPoly at h ⊢
    simpa only [eval_mul, mul_assoc] using h
  have h0 : Tendsto ((fun x => Q.eval x) * expPoly P) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun x => Q.eval x * expPoly P x) := by unfold expPoly; fun_prop
    have ht := (hc.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0 : ℝ))
    simpa [ContinuousWithinAt, Pi.mul_def, expPoly, hP] using ht
  have hinf : Tendsto ((fun x => Q.eval x) * expPoly P) atTop (𝓝 0) := by
    have h := tends_expPoly (Q * P)
    unfold expPoly at h ⊢
    simpa only [Pi.mul_def, eval_mul, mul_assoc] using h
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x _ => Q.hasDerivAt x) (fun x _ => hasDerivAt_expPoly P x)
    (hi Q (expDeriv P)) (hi Q.derivative P) h0 hinf

private lemma expDeriv_pow (n p : ℕ) :
    (expDeriv ^ p) (X ^ n) = ∑ k ∈ Finset.range (p + 1),
      C ((-1 : ℝ) ^ k * (p.choose k : ℝ) * (n.descFactorial (p - k) : ℝ)) *
        X ^ (n - (p - k)) := by
  have hc : Commute (-1 : Module.End ℝ (Polynomial ℝ)) Polynomial.derivative :=
    (Commute.one_left (Polynomial.derivative : Module.End ℝ (Polynomial ℝ))).neg_left
  have hdef : expDeriv = -1 + Polynomial.derivative := by
    simp [expDeriv, sub_eq_add_neg, add_comm]
  rw [hdef, hc.add_pow]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, Module.End.natCast_apply,
    Module.End.pow_apply _ (p - _)]
  apply Finset.sum_congr rfl
  intro k _
  have hneg (j : ℕ) (P : Polynomial ℝ) :
      ((-1 : Module.End ℝ (Polynomial ℝ)) ^ j) P = (-1 : ℝ) ^ j • P := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ']
      simp only [LinearMap.neg_apply, Module.End.one_apply, mul_smul, neg_smul, one_smul]
  rw [hneg, smul_eq_C_mul]
  simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_C_mul, iterate_derivative_C_mul,
    iterate_derivative_X_pow_eq_C_mul]
  simp only [C_mul, mul_assoc]

/-- Rodrigues’ formula after removing the exponential weight from each derivative. -/
private lemma rodrigues (p a : ℕ) :
    (expDeriv ^ p) (X ^ (p + a)) = C (p.factorial : ℝ) * X ^ a * lag p a := by
  rw [expDeriv_pow, lag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k ≤ p := by simpa using hk
  rw [← C_mul_X_pow_eq_monomial, lagCoeff, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have he : p + a - (p - k) = a + k := by omega
  rw [he, pow_add]
  have hc : (p.choose k : ℝ) * (k.factorial : ℝ) * ((p - k).factorial : ℝ) =
      (p.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkp
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hcoef :
      (-1 : ℝ) ^ k * (p.choose k : ℝ) * (↑((p - k).factorial) * ↑((p + a).choose (p - k))) =
      (p.factorial : ℝ) * ((-1 : ℝ) ^ k * ↑((p + a).choose (p - k)) / ↑k.factorial) := by
    rw [← hc]
    field_simp
  rw [hcoef, C_mul]
  ring

private lemma expDeriv_eval_zero (n j : ℕ) (hj : j < n) :
    ((expDeriv ^ j) (X ^ n)).eval 0 = 0 := by
  rw [expDeriv_pow, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro k _
  simp [zero_pow (show n - (j - k) ≠ 0 by omega)]

private lemma moment_rodrigues (n j : ℕ) (hj : j ≤ n)
    (Q : Polynomial ℝ) :
    (∫ x in Ioi (0 : ℝ), Q.eval x * expPoly ((expDeriv ^ j) (X ^ n)) x) =
      (-1 : ℝ) ^ j * ∫ x in Ioi (0 : ℝ), (derivative^[j] Q).eval x * expPoly (X ^ n) x := by
  induction j generalizing Q with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, expPoly_parts _ _ (expDeriv_eval_zero n j (by omega)),
      ih (by omega), Function.iterate_succ_apply, pow_succ]
    ring

private lemma lag_moment (p a k : ℕ) (ha : 0 < a) :
    (∫ x in Ioi (0 : ℝ), x ^ k * expPoly (X ^ a * lag p a) x) =
      (-1 : ℝ) ^ p * (k.choose p : ℝ) * ((k + a).factorial : ℝ) := by
  have h := moment_rodrigues (p + a) p (by omega)
    (X ^ k : Polynomial ℝ)
  rw [rodrigues, iterate_derivative_X_pow_eq_C_mul] at h
  have hleft : (∫ x in Ioi (0 : ℝ), (X ^ k : Polynomial ℝ).eval x *
      expPoly (C (p.factorial : ℝ) * X ^ a * lag p a) x) =
      (p.factorial : ℝ) * ∫ x in Ioi (0 : ℝ), x ^ k * expPoly (X ^ a * lag p a) x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [expPoly]
    ring
  rw [hleft] at h
  have hright : (∫ x in Ioi (0 : ℝ),
      (C (k.descFactorial p : ℝ) * X ^ (k - p)).eval x * expPoly (X ^ (p + a)) x) =
      (k.descFactorial p : ℝ) * (((k - p + (p + a)).factorial : ℕ) : ℝ) := by
    rw [← moment_factorial, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp [expPoly, pow_add]
    ring
  rw [hright, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  by_cases hk : p ≤ k
  · rw [show k - p + (p + a) = k + a by omega] at h
    have hp : (p.factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    rw [h]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < p), Nat.cast_zero] at h ⊢
    have hp : (p.factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    rw [h]
    ring

private def mean : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ x in Ioi (0 : ℝ), expPoly P x
  map_add' P Q := by
    have h := integral_add (integrable_expPoly P) (integrable_expPoly Q)
    simpa only [expPoly, eval_add, add_mul] using h
  map_smul' c P := by
    change (∫ x in Ioi (0 : ℝ), expPoly (c • P) x) = c * ∫ x in Ioi (0 : ℝ), expPoly P x
    rw [← integral_const_mul]
    simp only [expPoly, eval_smul, smul_eq_mul, mul_assoc]

private lemma mean_C_mul (c : ℝ) (P : Polynomial ℝ) : mean (C c * P) = c * mean P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma mean_boundary (P : Polynomial ℝ) (hP : P.eval 0 = 0) :
    mean (expDeriv P) = 0 := by
  have h := expPoly_parts P (1 : Polynomial ℝ) hP
  simpa [mean] using h

private lemma mean_X_pow_mul_lag (p a k : ℕ) (ha : 0 < a) :
    mean (X ^ k * (X ^ a * lag p a)) =
      (-1 : ℝ) ^ p * (k.choose p : ℝ) * ((k + a).factorial : ℝ) := by
  simpa only [mean, LinearMap.coe_mk, AddHom.coe_mk, expPoly, eval_mul,
    eval_pow, eval_X, mul_assoc] using lag_moment p a k ha

private lemma mean_lag_orthogonal (p a : ℕ) (ha : 0 < a) (Q : Polynomial ℝ)
    (hQ : Q.natDegree < p) : mean (Q * (X ^ a * lag p a)) = 0 := by
  have h := moment_rodrigues (p + a) p (by omega) Q
  rw [rodrigues, Polynomial.iterate_derivative_eq_zero hQ] at h
  simp only [eval_zero, zero_mul, integral_zero, mul_zero] at h
  have hM : mean (Q * (C (p.factorial : ℝ) * X ^ a * lag p a)) = 0 := by
    simpa only [mean, LinearMap.coe_mk, AddHom.coe_mk, expPoly, eval_mul, mul_assoc] using h
  rw [show Q * (C (p.factorial : ℝ) * X ^ a * lag p a) =
    C (p.factorial : ℝ) * (Q * (X ^ a * lag p a)) by ring, mean_C_mul] at hM
  exact (mul_eq_zero.mp hM).resolve_left (by positivity)

private lemma mean_lag_square_shift (p a s : ℕ) (ha : 0 < a) :
    mean (X ^ (a + s) * lag p a ^ 2) =
      ∑ k ∈ Finset.range (p + 1), lagCoeff p a k *
        ((-1 : ℝ) ^ p * ((s + k).choose p : ℝ) * ((s + k + a).factorial : ℝ)) := by
  calc
    _ = mean ((X ^ s * (X ^ a * lag p a)) * lag p a) := by congr 1; rw [pow_add]; ring
    _ = mean ((X ^ s * (X ^ a * lag p a)) *
        ∑ k ∈ Finset.range (p + 1), monomial k (lagCoeff p a k)) := rfl
    _ = _ := by
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← C_mul_X_pow_eq_monomial,
        show (X ^ s * (X ^ a * lag p a)) * (C (lagCoeff p a k) * X ^ k) =
          C (lagCoeff p a k) * (X ^ (s + k) * (X ^ a * lag p a)) by rw [pow_add]; ring,
        mean_C_mul, mean_X_pow_mul_lag p a _ ha]

private lemma negative_one_sq_nat (p : ℕ) :
    (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
  rw [← mul_pow]
  norm_num

private lemma mean_lag_square (p a : ℕ) (ha : 0 < a) :
    mean (X ^ a * lag p a ^ 2) = ((p + a).factorial : ℝ) / (p.factorial : ℝ) := by
  have h := mean_lag_square_shift p a 0 ha
  simp only [add_zero, zero_add] at h
  rw [h, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => ?_), zero_add]
  · simp only [lagCoeff, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one]
    have hp : (p.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [pow_two, negative_one_sq_nat]
  · rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero,
      zero_mul, mul_zero]

private lemma mean_lag_square_one (p : ℕ) :
    mean (X * lag p 1 ^ 2) = (p : ℝ) + 1 := by
  simpa only [pow_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    mul_div_cancel_right₀ _ (show (p.factorial : ℝ) ≠ 0 by positivity)]
    using mean_lag_square p 1 (by omega)

private lemma mean_lag_square_two (p : ℕ) :
    mean (X ^ 2 * lag p 1 ^ 2) = 2 * ((p : ℝ) + 1) ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, mean_lag_square_shift _ _ _ (by omega)]
  cases p with
  | zero => norm_num [lagCoeff, Finset.sum_range_succ]
  | succ p =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun k hk => ?_), zero_add]
    · have hchoose : (2 + p).choose (1 + p) = p + 2 := by
        rw [show 2 + p = p + 2 by omega, show 1 + p = p + 1 by omega,
          ← Nat.choose_symm (by omega : p + 1 ≤ p + 2),
          show p + 2 - (p + 1) = 1 by omega, Nat.choose_one_right]
      simp only [lagCoeff, show p + 1 - p = 1 by omega, Nat.choose_one_right,
        Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
        show 1 + p = p + 1 by omega, Nat.choose_self,
        show 1 + (p + 1) = 1 + p + 1 by omega]
      push_cast
      simp only [show p + 3 = (p + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hp : (p.factorial : ℝ) ≠ 0 := by positivity
      rw [pow_succ' (-1 : ℝ) p]
      field_simp
      ring_nf
      rw [hchoose, pow_mul, pow_two, negative_one_sq_nat]
      push_cast
      ring
    · have hk' : k < p := Finset.mem_range.mp hk
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 + k < p + 1), Nat.cast_zero,
        mul_zero, zero_mul, mul_zero]

private lemma lag_natDegree_le (p a : ℕ) : (lag p a).natDegree ≤ p := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [lag_coeff, if_neg (by omega)]

private lemma lag_derivative_succ (p a : ℕ) :
    (lag (p + 1) a).derivative = -lag p (a + 1) := by
  ext k
  rw [coeff_derivative, coeff_neg, lag_coeff, lag_coeff]
  by_cases hk : k ≤ p
  · rw [if_pos hk, if_pos (by omega : k + 1 ≤ p + 1)]
    unfold lagCoeff
    rw [show p + 1 + a = p + (a + 1) by omega, show p + 1 - (k + 1) = p - k by omega,
      Nat.factorial_succ, pow_succ]
    push_cast
    have hfa : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [if_neg hk, if_neg (by omega : ¬ k + 1 ≤ p + 1), neg_zero, zero_mul]

private lemma mean_lag_cross (p : ℕ) :
    mean (X * lag p 1 * (lag p 1).derivative) = 0 := by
  cases p with
  | zero => simp [lag, lagCoeff]
  | succ p =>
    rw [show X * lag (p + 1) 1 *
      (lag (p + 1) 1).derivative = (lag (p + 1) 1).derivative *
        (X ^ 1 * lag (p + 1) 1) by ring]
    apply mean_lag_orthogonal _ _ (by omega)
    rw [lag_derivative_succ, natDegree_neg]
    exact (lag_natDegree_le p _).trans_lt (Nat.lt_succ_self p)

private lemma mean_lag_deriv_square (p : ℕ) :
    mean (X ^ 2 * (lag p 1).derivative ^ 2) = (p : ℝ) * ((p : ℝ) + 1) := by
  cases p with
  | zero => simp [lag, lagCoeff]
  | succ p =>
    rw [lag_derivative_succ, neg_sq,
      mean_lag_square _ _ (by omega)]
    have hf : (p.factorial : ℝ) ≠ 0 := by positivity
    simp only [show p + 2 = (p + 1) + 1 by rfl, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    field_simp

private lemma expDeriv_apply (P : Polynomial ℝ) : expDeriv P = P.derivative - P := by
  simp [expDeriv, LinearMap.sub_apply]

private lemma mean_energyPoly (p : ℕ) :
    mean (energyPoly p ^ 2) = ((p : ℝ) + 1) * (2 * (p : ℝ) + 1) := by
  let L := lag p 1
  have h1 : mean (X * L ^ 2) = (p : ℝ) + 1 := mean_lag_square_one p
  have h2 : mean (X ^ 2 * L ^ 2) = 2 * ((p : ℝ) + 1) ^ 2 := mean_lag_square_two p
  have h3 : mean (X ^ 2 * L.derivative ^ 2) = (p : ℝ) * ((p : ℝ) + 1) :=
    mean_lag_deriv_square p
  have h4 : mean (X * L * L.derivative) = 0 := mean_lag_cross p
  have hb := mean_boundary (X * L ^ 2) (by simp)
  have hb' : expDeriv (X * L ^ 2) =
      L ^ 2 + C 2 * (X * L * L.derivative) - X * L ^ 2 := by
    rw [expDeriv_apply, derivative_mul, derivative_pow, derivative_X]
    norm_num
    ring
  rw [hb', map_sub, map_add, mean_C_mul, h4, h1] at hb
  have hc := mean_boundary (X ^ 2 * L ^ 2) (by simp)
  have hc' : expDeriv (X ^ 2 * L ^ 2) =
      C 2 * (X * L ^ 2) + C 2 * (X ^ 2 * L * L.derivative) - X ^ 2 * L ^ 2 := by
    rw [expDeriv_apply, derivative_mul, derivative_pow, derivative_pow, derivative_X]
    norm_num
    ring
  rw [hc', map_sub, map_add, mean_C_mul, mean_C_mul, h1, h2] at hc
  have he : energyPoly p ^ 2 = L ^ 2 - C 2 * (X * L ^ 2) + X ^ 2 * L ^ 2 +
      C 4 * (X * L * L.derivative) - C 4 * (X ^ 2 * L * L.derivative) +
      C 4 * (X ^ 2 * L.derivative ^ 2) := by
    change ((1 - X) * L + C 2 * X * L.derivative) ^ 2 = _
    simp only [Polynomial.C_ofNat]
    ring
  rw [he, map_add, map_sub, map_add, map_add, map_sub,
    mean_C_mul, mean_C_mul, mean_C_mul, mean_C_mul, h1, h2, h3, h4]
  linear_combination hb - 2 * hc

private lemma radial_energy (p : ℕ) :
    (∫ r in Ioi (0 : ℝ), r * radialDeriv p r ^ 2) =
      ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) / 2 := by
  have h := integral_comp_rpow_Ioi (expPoly (energyPoly p ^ 2)) (p := 2) (by norm_num)
  simp only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, smul_eq_mul] at h
  change (∫ r in Ioi (0 : ℝ), (2 * r) * expPoly (energyPoly p ^ 2) (r ^ 2)) =
    mean (energyPoly p ^ 2) at h
  have he : 2 * (∫ r in Ioi (0 : ℝ), r * radialDeriv p r ^ 2) =
      mean (energyPoly p ^ 2) := by
    rw [← integral_const_mul, ← h]
    apply integral_congr_ae
    filter_upwards with r
    rw [radialDeriv_poly, mul_pow, ← Real.exp_nat_mul]
    simp [expPoly]
    ring_nf
  rw [mean_energyPoly] at he
  linarith

private theorem evaluation (p : ℕ) :
    (∫ q in Ioi (0 : ℝ),
        q ^ 3 * (∫ r in Ioi (0 : ℝ),
          besselJ0 (q * r) * Real.exp (-r ^ 2 / 2) * genLaguerre p 1 (r ^ 2) * r ^ 2) ^ 2) =
        ((p + 1 : ℝ) * (2 * p + 1 : ℝ)) / 2 := by
  rw [← radial_energy, ← hankel_energy]
  congr 1
  funext q
  congr 2
  apply integral_congr_ae
  filter_upwards with r
  rw [radial, lag_eval]
  ring

end

end OMA.S_mo_403616

theorem OMA.solution : type_of% @OMA.S_mo_403616.main := by
  exact OMA.S_mo_403616.evaluation
