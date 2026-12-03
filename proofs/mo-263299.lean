import OMAStatements.S_mo_263299
import Mathlib
open OMA.S_mo_263299
open MeasureTheory Set Filter ProbabilityTheory
open scoped FourierTransform RealInnerProductSpace Topology

namespace OMA.Mo263299Proof

noncomputable def liftReal (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

noncomputable def positiveDensity (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (f x)

noncomputable def phase (r x : ℝ) : ℂ :=
  Complex.exp ((↑(r * x) : ℂ) * Complex.I)

lemma density_charFun {f : ℝ → ℝ} (hf : Measurable f) (r : ℝ) :
    charFun (positiveDensity f) r = ∫ x, max (f x) 0 • phase r x := by
  unfold positiveDensity
  rw [charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', phase, Complex.ofReal_mul]

lemma integrable_phase {f : ℝ → ℝ} (hf : Integrable f) (r : ℝ) :
    Integrable (fun x => max (f x) 0 • phase r x) := by
  have hc : Continuous (phase r) := by
    unfold phase
    fun_prop
  refine hf.pos_part.mono (hf.pos_part.aestronglyMeasurable.smul hc.aestronglyMeasurable) ?_
  filter_upwards with x
  have hn : ‖phase r x‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]
  rw [norm_smul, hn, mul_one]

lemma fourier_density {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f) (w : ℝ) :
    𝓕 (liftReal f) w =
      charFun (positiveDensity f) (-2 * Real.pi * w) -
        charFun (positiveDensity (-f)) (-2 * Real.pi * w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, density_charFun hm, density_charFun hm.neg,
    ← integral_sub (integrable_phase hf _) (integrable_phase hf.neg _)]
  apply integral_congr_ae
  filter_upwards with x
  have hx : -2 * Real.pi * x * w = (-2 * Real.pi * w) * x := by ring
  rw [hx]
  change phase (-2 * Real.pi * w) x • liftReal f x =
    max (f x) 0 • phase (-2 * Real.pi * w) x -
      max (-f x) 0 • phase (-2 * Real.pi * w) x
  have hmax : max (f x) 0 - max (-f x) 0 = f x := by
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  rw [← sub_smul, hmax]
  simpa only [smul_eq_mul, Complex.real_smul, liftReal] using
    (mul_comm (phase (-2 * Real.pi * w) x) (f x : ℂ))

lemma ae_zero_of_fourier_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ w : ℝ, 𝓕 (liftReal f) w = 0) : f =ᵐ[volume] 0 := by
  let g := hf.aemeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf.aemeasurable.ae_eq_mk
  have hm : Measurable g := hf.aemeasurable.measurable_mk
  have hg : Integrable g := hf.congr hfg
  have hfgc : liftReal f =ᵐ[volume] liftReal g := by
    filter_upwards [hfg] with x hx
    simp only [liftReal, hx]
  let : IsFiniteMeasure (positiveDensity g) :=
    isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  let : IsFiniteMeasure (positiveDensity (-g)) :=
    isFiniteMeasure_withDensity_ofReal hg.neg.hasFiniteIntegral
  have hmeas : positiveDensity g = positiveDensity (-g) := by
    apply Measure.ext_of_charFun
    funext r
    have hc : (-2 * Real.pi : ℝ) ≠ 0 :=
      mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hw : -2 * Real.pi * (r / (-2 * Real.pi)) = r := by
      field_simp [hc, Real.pi_ne_zero]
    have h := (Real.fourier_congr_ae hfgc (r / (-2 * Real.pi))).symm.trans
      (hz (r / (-2 * Real.pi)))
    rw [fourier_density hm hg, hw] at h
    exact sub_eq_zero.mp h
  have hs : (positiveDensity g).MutuallySingular (positiveDensity (-g)) :=
    withDensity_ofReal_mutuallySingular (μ := (volume : Measure ℝ)) hm
  rw [← hmeas] at hs
  have hp : positiveDensity g = 0 :=
    (Measure.MutuallySingular.self_iff _).1 hs
  have hn : positiveDensity (-g) = 0 := hmeas.symm.trans hp
  have hp' := withDensity_eq_zero hm.ennreal_ofReal.aemeasurable hp
  have hn' := withDensity_eq_zero hm.neg.ennreal_ofReal.aemeasurable hn
  refine hfg.trans ?_
  filter_upwards [hp', hn'] with x hx hy
  have hx' : ENNReal.ofReal (g x) = 0 := hx
  have hy' : ENNReal.ofReal (-g x) = 0 := hy
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx')
    (neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hy'))

lemma integrable_exp_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-c * |x|)) := by
  have hl : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    change Real.exp (c * x) = Real.exp (-c * |x|)
    rw [abs_of_nonpos (show x ≤ 0 from hx)]
    congr 1
    ring
  have hr : IntegrableOn (fun x : ℝ => Real.exp (-c * |x|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    change Real.exp (-c * x) = Real.exp (-c * |x|)
    rw [abs_of_pos (show 0 < x from hx)]
  have hu := hl.union hr
  rw [← compl_Iic, union_compl_self] at hu
  exact integrableOn_univ.mp hu

lemma density_exp_integrable {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C * Real.exp (-|x|)) {r : ℝ}
    (hr : r ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    Integrable (fun x : ℝ => Real.exp (r * x)) (positiveDensity f) := by
  have he : Measurable (fun x : ℝ => Real.exp (r * x)) := by fun_prop
  refine ⟨he.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all (positiveDensity f) fun x => (Real.exp_pos (r * x)).le)).2 ?_⟩
  unfold positiveDensity
  rw [lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal he.ennreal_ofReal]
  refine lt_of_le_of_lt (lintegral_mono ?_)
    (((integrable_exp_abs (c := 1 / 2) (by norm_num)).const_mul C).lintegral_lt_top)
  intro x
  change ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp (r * x)) ≤
    ENNReal.ofReal (C * Real.exp (-(1 / 2 : ℝ) * |x|))
  rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos (r * x)).le]
  apply ENNReal.ofReal_le_ofReal
  have hab : |r| ≤ 1 / 2 := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
  have hx : r * x ≤ (1 / 2 : ℝ) * |x| := calc
    r * x ≤ |r * x| := le_abs_self _
    _ = |r| * |x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  calc
    Real.exp (r * x) * f x ≤ Real.exp (r * x) * (C * Real.exp (-|x|)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb x)) (Real.exp_pos _).le
    _ = C * Real.exp (r * x - |x|) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC

lemma analytic_density_charFun {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C * Real.exp (-|x|)) (w : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => charFun (positiveDensity f) (-2 * Real.pi * u)) w := by
  have hs : Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ integrableExpSet id (positiveDensity f) := by
    intro r hr
    exact density_exp_integrable hm hC hb hr
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (positiveDensity f)) :=
    interior_mono hs (by rw [isOpen_Ioo.interior_eq]; norm_num [Set.mem_Ioo])
  let L : ℝ → ℂ := fun u => (↑(-2 * Real.pi * u : ℝ) : ℂ) * Complex.I
  have hRe : (L w).re = 0 := by simp [L, Complex.mul_re]
  have hM : AnalyticAt ℂ (complexMGF id (positiveDensity f)) (L w) :=
    analyticAt_complexMGF (by rw [hRe]; exact h0)
  have hlin : AnalyticAt ℝ (fun u : ℝ => -2 * Real.pi * u) w :=
    analyticAt_const.mul analyticAt_id
  have hL : AnalyticAt ℝ L w := by
    have hcast : AnalyticAt ℝ (fun u : ℝ => (↑(-2 * Real.pi * u : ℝ) : ℂ)) w :=
      (Complex.ofRealCLM.analyticAt _).comp hlin
    exact hcast.mul analyticAt_const
  have h := (hM.restrictScalars (𝕜 := ℝ)).comp hL
  simpa only [Function.comp_def, L, complexMGF_id_mul_I] using h

lemma analytic_fourier {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f) (hf : Integrable f)
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C * Real.exp (-|x|)) :
    AnalyticOnNhd ℝ (𝓕 (liftReal f)) univ := by
  have heq : 𝓕 (liftReal f) = fun w =>
      charFun (positiveDensity f) (-2 * Real.pi * w) -
        charFun (positiveDensity (-f)) (-2 * Real.pi * w) :=
    funext (fourier_density hm hf)
  rw [heq]
  intro w _
  exact (analytic_density_charFun hm hC hb w).sub
    (analytic_density_charFun hm.neg hC (fun x => by simpa only [Pi.neg_apply, abs_neg] using hb x) w)

lemma convolution_cancel {k h : ℝ → ℝ} {C : ℝ} (hk : Continuous k) (hk₀ : k 0 ≠ 0)
    (hC : 0 ≤ C) (hb : ∀ x, |k x| ≤ C * Real.exp (-|x|)) (hh : Integrable h)
    (hz : ∀ t : ℝ, (∫ s : ℝ, k (t - s) * h s) = 0) : h =ᵐ[volume] 0 := by
  have hki : Integrable k := by
    refine ((integrable_exp_abs (c := 1) zero_lt_one).const_mul C).mono'
      hk.aestronglyMeasurable ?_
    filter_upwards with x
    simpa only [Real.norm_eq_abs, neg_mul, one_mul] using hb x
  have hkc : Integrable (liftReal k) := hki.ofReal
  have hhc : Integrable (liftReal h) := hh.ofReal
  have hconv :
      convolution (liftReal h) (liftReal k) (ContinuousLinearMap.mul ℂ ℂ) volume = 0 := by
    funext t
    rw [convolution_mul]
    change (∫ s : ℝ, (h s : ℂ) * (k (t - s) : ℂ)) = 0
    simp_rw [mul_comm (h _ : ℂ), ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, hz t, Complex.ofReal_zero]
  have hprod (w : ℝ) : 𝓕 (liftReal h) w * 𝓕 (liftReal k) w = 0 := by
    rw [← Real.fourier_mul_convolution_eq hhc hkc w, hconv,
      Real.fourier_real_eq_integral_exp_smul]
    simp
  have hcont : Continuous (𝓕 (liftReal h)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hhc
  apply ae_zero_of_fourier_zero hh
  intro w
  by_contra hw
  have hlocal : 𝓕 (liftReal k) =ᶠ[𝓝 w] (0 : ℝ → ℂ) := by
    filter_upwards [hcont.continuousAt.eventually_ne hw] with u hu
    exact (mul_eq_zero.mp (hprod u)).resolve_left hu
  have han0 : AnalyticOnNhd ℝ (0 : ℝ → ℂ) univ := by
    intro x _
    exact analyticAt_const
  have hzero := (analytic_fourier hk.measurable hki hC hb).eq_of_eventuallyEq han0 hlocal
  have hae := ae_zero_of_fourier_zero hki (fun x => congrFun hzero x)
  have heq : k = (0 : ℝ → ℝ) := Measure.eq_of_ae_eq hae hk continuous_const
  exact hk₀ (congrFun heq 0)

noncomputable def q (x : ℝ) : ℝ := Real.exp (-(x - 1) ^ 2 / 2)

lemma q_pos (x : ℝ) : 0 < q x := Real.exp_pos _

lemma q_le_one (x : ℝ) : q x ≤ 1 := by
  unfold q
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))

lemma q_continuous : Continuous q := by
  unfold q
  fun_prop

lemma gaussian_slope_bound (y : ℝ) : |y| * Real.exp (-y ^ 2 / 2) ≤ 1 := by
  have hy : |y| ≤ Real.exp (y ^ 2 / 2) := calc
    |y| ≤ y ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    _ ≤ _ := Real.add_one_le_exp _
  have hh := mul_le_mul_of_nonneg_right hy (Real.exp_pos (-y ^ 2 / 2)).le
  rwa [← Real.exp_add, show y ^ 2 / 2 + -y ^ 2 / 2 = 0 by ring, Real.exp_zero] at hh

lemma q_hasDerivAt (x : ℝ) : HasDerivAt q (-(x - 1) * q x) x := by
  have h := ((((hasDerivAt_id x).sub_const 1).pow 2).neg.div_const 2).exp
  convert h using 1 <;> first | rfl | (simp [q]; ring)

lemma q_sub_bound (x y : ℝ) : |q x - q y| ≤ |x - y| := by
  have hb (z : ℝ) : ‖deriv q z‖ ≤ 1 := by
    rw [(q_hasDerivAt z).deriv, norm_mul, norm_neg, Real.norm_eq_abs,
      Real.norm_of_nonneg (q_pos z).le]
    exact gaussian_slope_bound (z - 1)
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (q_hasDerivAt z).differentiableAt) (fun z _ => hb z)
      (mem_univ y) (mem_univ x)

lemma q_tail_bound (x : ℝ) : |x| * q x ≤ 2 := by
  have hx : |x| ≤ |x - 1| + 1 := calc
    |x| = |(x - 1) + 1| := by rw [sub_add_cancel]
    _ ≤ _ := by simpa using abs_add_le (x - 1) (1 : ℝ)
  have h := mul_le_mul_of_nonneg_right hx (q_pos x).le
  have hs : |x - 1| * q x ≤ 1 := gaussian_slope_bound (x - 1)
  rw [add_mul, one_mul] at h
  linarith [q_le_one x]

noncomputable def scaledKernel (a t : ℝ) : ℝ := q (a * Real.exp t)

noncomputable def evenKernel (t : ℝ) : ℝ :=
  (scaledKernel 1 t - scaledKernel 2 t) +
    (scaledKernel (-1) t - scaledKernel (-2) t)

noncomputable def oddKernel (t : ℝ) : ℝ := scaledKernel 1 t - scaledKernel (-1) t

lemma scaled_continuous (a : ℝ) : Continuous (scaledKernel a) :=
  q_continuous.comp (continuous_const.mul Real.continuous_exp)

lemma scaled_tail {a : ℝ} (ha : 1 ≤ |a|) (t : ℝ) :
    scaledKernel a t ≤ 2 * Real.exp (-t) := by
  have h := q_tail_bound (a * Real.exp t)
  rw [abs_mul, abs_of_pos (Real.exp_pos t)] at h
  have h' : Real.exp t * q (a * Real.exp t) ≤ 2 := calc
    _ ≤ (|a| * Real.exp t) * q (a * Real.exp t) := by
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_right ha (Real.exp_pos t).le)
        (q_pos _).le
    _ ≤ _ := h
  have he : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply le_of_mul_le_mul_left ?_ (Real.exp_pos t)
  calc
    Real.exp t * scaledKernel a t ≤ 2 := h'
    _ = Real.exp t * (2 * Real.exp (-t)) := by linear_combination -2 * he

lemma scaled_diff {a b : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : |a - b| ≤ 4)
    (t : ℝ) : |scaledKernel a t - scaledKernel b t| ≤ 4 * Real.exp (-|t|) := by
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht, neg_neg]
    calc
      _ ≤ |a * Real.exp t - b * Real.exp t| := q_sub_bound _ _
      _ = |a - b| * Real.exp t := by
        rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos t)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (Real.exp_pos t).le
  · rw [abs_of_nonneg ht]
    have ha' : 0 ≤ scaledKernel a t := (q_pos _).le
    have hb' : 0 ≤ scaledKernel b t := (q_pos _).le
    calc
      _ ≤ |scaledKernel a t| + |scaledKernel b t| := abs_sub _ _
      _ = scaledKernel a t + scaledKernel b t := by rw [abs_of_nonneg ha', abs_of_nonneg hb']
      _ ≤ _ := by linarith [scaled_tail ha t, scaled_tail hb t]

lemma even_bound (t : ℝ) : |evenKernel t| ≤ 8 * Real.exp (-|t|) := by
  unfold evenKernel
  have h₁ := scaled_diff (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num) t
  have h₂ := scaled_diff (a := -1) (b := -2) (by norm_num) (by norm_num) (by norm_num) t
  linarith [abs_add_le (scaledKernel 1 t - scaledKernel 2 t)
    (scaledKernel (-1) t - scaledKernel (-2) t)]

lemma odd_bound (t : ℝ) : |oddKernel t| ≤ 4 * Real.exp (-|t|) :=
  scaled_diff (by norm_num) (by norm_num) (by norm_num) t

lemma even_ne : evenKernel 0 ≠ 0 := by
  have h₁ : q 2 < q 1 := by
    unfold q
    apply Real.exp_lt_exp.mpr
    norm_num
  have h₂ : q (-2) < q (-1) := by
    unfold q
    apply Real.exp_lt_exp.mpr
    norm_num
  simp only [evenKernel, scaledKernel, Real.exp_zero, mul_one]
  linarith

lemma odd_ne : oddKernel 0 ≠ 0 := by
  have h : q (-1) < q 1 := by
    unfold q
    apply Real.exp_lt_exp.mpr
    norm_num
  simp only [oddKernel, scaledKernel, Real.exp_zero, mul_one]
  linarith

noncomputable def chart (σ s : ℝ) : ℝ := σ * Real.exp (-s)

noncomputable def pull (σ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-s) * g (chart σ s)

lemma chart_deriv (σ s : ℝ) : HasDerivAt (chart σ) (-σ * Real.exp (-s)) s := by
  change HasDerivAt (fun y : ℝ => σ * Real.exp (-y)) _ s
  simpa [mul_neg] using (((hasDerivAt_id s).neg.exp).const_mul σ)

lemma chart_injective {σ : ℝ} (hσ : |σ| = 1) : Function.Injective (chart σ) := by
  have hn : σ ≠ 0 := by
    intro hz
    simp [hz] at hσ
  intro x y heq
  exact neg_injective (Real.exp_injective (mul_left_cancel₀ hn heq))

lemma chart_deriv_abs {σ : ℝ} (hσ : |σ| = 1) (s : ℝ) :
    |-σ * Real.exp (-s)| = Real.exp (-s) := by
  rw [abs_mul, abs_neg, hσ, abs_of_pos (Real.exp_pos _), one_mul]

lemma range_chart_one : range (chart 1) = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    simpa [chart] using Real.exp_pos (-s)
  · intro hx
    exact ⟨-Real.log x, by simpa [chart] using Real.exp_log hx⟩

lemma range_chart_neg_one : range (chart (-1)) = Iio 0 := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    simpa [chart] using neg_neg_of_pos (Real.exp_pos (-s))
  · intro hx
    have h : 0 < -x := neg_pos.mpr hx
    exact ⟨-Real.log (-x), by simp only [chart, neg_neg, Real.exp_log h, neg_one_mul]⟩

lemma integrable_pull {σ : ℝ} (hσ : |σ| = 1) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (pull σ g) := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun s _ => (chart_deriv σ s).hasDerivWithinAt)
    (chart_injective hσ).injOn g).mp hg.integrableOn
  change Integrable (fun s => Real.exp (-s) * g (chart σ s))
  simpa only [chart_deriv_abs hσ, smul_eq_mul, integrableOn_univ] using h

lemma integral_pull {σ : ℝ} (hσ : |σ| = 1) (g : ℝ → ℝ) :
    ∫ s, pull σ g s = ∫ x in range (chart σ), g x := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun s _ => (chart_deriv σ s).hasDerivWithinAt) (chart_injective hσ).injOn g
  simpa only [chart_deriv_abs hσ, smul_eq_mul, setIntegral_univ, image_univ, pull] using h.symm

lemma split_integral {g : ℝ → ℝ} (hg : Integrable g) :
    (∫ x in Ioi 0, g x) + (∫ x in Iio 0, g x) = ∫ x, g x := by
  rw [Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume) (a := (0 : ℝ)))]
  simpa only [compl_Ioi] using integral_add_compl measurableSet_Ioi hg

noncomputable def weighted (f : ℝ → ℝ) (θ x : ℝ) : ℝ := q (θ * x) * f x

lemma integrable_weighted {f : ℝ → ℝ} (hf : Integrable f) (θ : ℝ) :
    Integrable (weighted f θ) := by
  apply hf.bdd_mul (c := 1)
    ((q_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
  filter_upwards with x
  change ‖q (θ * x)‖ ≤ 1
  rw [Real.norm_of_nonneg (q_pos _).le]
  exact q_le_one _

lemma pull_weighted (σ : ℝ) (f : ℝ → ℝ) (a t s : ℝ) :
    pull σ (weighted f (a * Real.exp t)) s =
      scaledKernel (a * σ) (t - s) * pull σ f s := by
  have ha : a * Real.exp t * (σ * Real.exp (-s)) = (a * σ) * Real.exp (t - s) := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  unfold pull weighted chart scaledKernel
  rw [ha]
  ring

noncomputable def paired (f : ℝ → ℝ) (a t s : ℝ) : ℝ :=
  scaledKernel a (t - s) * pull 1 f s + scaledKernel (-a) (t - s) * pull (-1) f s

lemma paired_eq (f : ℝ → ℝ) (a t : ℝ) :
    paired f a t = pull 1 (weighted f (a * Real.exp t)) +
      pull (-1) (weighted f (a * Real.exp t)) := by
  funext s
  simp only [Pi.add_apply, pull_weighted, mul_one, mul_neg, paired]

lemma integrable_paired {f : ℝ → ℝ} (hf : Integrable f) (a t : ℝ) :
    Integrable (paired f a t) := by
  rw [paired_eq]
  have hw := integrable_weighted hf (a * Real.exp t)
  exact (integrable_pull (by norm_num) hw).add (integrable_pull (by norm_num) hw)

lemma integral_paired {f : ℝ → ℝ} (hf : Integrable f) (a t : ℝ) :
    ∫ s, paired f a t s = ∫ x, weighted f (a * Real.exp t) x := by
  have hw := integrable_weighted hf (a * Real.exp t)
  have h₁ : |(1 : ℝ)| = 1 := by norm_num
  have h₂ : |(-1 : ℝ)| = 1 := by norm_num
  rw [paired_eq]
  change ∫ s, (pull 1 (weighted f (a * Real.exp t)) s +
    pull (-1) (weighted f (a * Real.exp t)) s) = _
  rw [integral_add (integrable_pull h₁ hw) (integrable_pull h₂ hw),
    integral_pull h₁, integral_pull h₂, range_chart_one, range_chart_neg_one]
  exact split_integral hw

lemma even_convolution {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ a t, (∫ s, paired f a t s) = 0) (t : ℝ) :
    ∫ s, evenKernel (t - s) * (pull 1 f + pull (-1) f) s = 0 := by
  have h (s : ℝ) : evenKernel (t - s) * (pull 1 f + pull (-1) f) s =
      (paired f 1 t s + paired f (-1) t s) -
        (paired f 2 t s + paired f (-2) t s) := by
    simp only [evenKernel, paired, Pi.add_apply, neg_neg]
    ring
  simp_rw [h]
  change (∫ s, (paired f 1 t + paired f (-1) t) s -
    (paired f 2 t + paired f (-2) t) s) = 0
  rw [integral_sub ((integrable_paired hf 1 t).add (integrable_paired hf (-1) t))
    ((integrable_paired hf 2 t).add (integrable_paired hf (-2) t))]
  simp only [Pi.add_apply, integral_add (integrable_paired hf 1 t) (integrable_paired hf (-1) t),
    integral_add (integrable_paired hf 2 t) (integrable_paired hf (-2) t), hz, add_zero, sub_zero]

lemma odd_convolution {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ a t, (∫ s, paired f a t s) = 0) (t : ℝ) :
    ∫ s, oddKernel (t - s) * (pull 1 f - pull (-1) f) s = 0 := by
  have h (s : ℝ) : oddKernel (t - s) * (pull 1 f - pull (-1) f) s =
      paired f 1 t s - paired f (-1) t s := by
    simp only [oddKernel, paired, Pi.sub_apply, neg_neg]
    ring
  simp_rw [h]
  rw [integral_sub (integrable_paired hf 1 t) (integrable_paired hf (-1) t)]
  simp only [hz, sub_zero]

lemma integral_pull_norm_eq_zero {σ : ℝ} (hσ : |σ| = 1) {f : ℝ → ℝ}
    (h : pull σ f =ᵐ[volume] 0) :
    ∫ x in range (chart σ), ‖f x‖ = 0 := by
  rw [← integral_pull hσ (fun x => ‖f x‖)]
  have heq : pull σ (fun x => ‖f x‖) =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [h] with s hs
    change Real.exp (-s) * ‖f (chart σ s)‖ = 0
    rw [← Real.norm_of_nonneg (Real.exp_pos (-s)).le, ← norm_mul]
    change ‖pull σ f s‖ = 0
    rw [hs, Pi.zero_apply, norm_zero]
  rw [integral_congr_ae heq]
  simp

lemma ae_zero_of_weighted {f : ℝ → ℝ} (hf : Integrable f)
    (hz : ∀ θ, (∫ x, weighted f θ x) = 0) : f =ᵐ[volume] 0 := by
  have hp := integrable_pull (σ := 1) (by norm_num) hf
  have hm := integrable_pull (σ := -1) (by norm_num) hf
  have hz' (a t : ℝ) : (∫ s, paired f a t s) = 0 :=
    (integral_paired hf a t).trans (hz _)
  have he : Continuous evenKernel :=
    ((scaled_continuous 1).sub (scaled_continuous 2)).add
      ((scaled_continuous (-1)).sub (scaled_continuous (-2)))
  have ho : Continuous oddKernel := (scaled_continuous 1).sub (scaled_continuous (-1))
  have hs := convolution_cancel he even_ne (by norm_num) even_bound (hp.add hm)
    (even_convolution hf hz')
  have hd := convolution_cancel ho odd_ne (by norm_num) odd_bound (hp.sub hm)
    (odd_convolution hf hz')
  have hp₀ : pull 1 f =ᵐ[volume] 0 := by
    filter_upwards [hs, hd] with s h₁ h₂
    change pull 1 f s + pull (-1) f s = 0 at h₁
    change pull 1 f s - pull (-1) f s = 0 at h₂
    change pull 1 f s = 0
    linarith
  have hm₀ : pull (-1) f =ᵐ[volume] 0 := by
    filter_upwards [hs, hd] with s h₁ h₂
    change pull 1 f s + pull (-1) f s = 0 at h₁
    change pull 1 f s - pull (-1) f s = 0 at h₂
    change pull (-1) f s = 0
    linarith
  have hpos := integral_pull_norm_eq_zero (by norm_num) hp₀
  have hneg := integral_pull_norm_eq_zero (by norm_num) hm₀
  rw [range_chart_one] at hpos
  rw [range_chart_neg_one] at hneg
  have hzero : (∫ x, ‖f x‖) = 0 := by
    rw [← split_integral hf.norm, hpos, hneg, add_zero]
  have hnorm := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (f x)) hf.norm).mp hzero
  filter_upwards [hnorm] with x hx
  exact norm_eq_zero.mp hx

end OMA.Mo263299Proof

open OMA.Mo263299Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263299.main) := by
  rintro ⟨f, hf, hne, hz⟩
  apply hne
  exact ae_iff.mp (ae_zero_of_weighted hf hz)
