import OMAStatements.S_mo_332393

/-!
# An expectation of a complex Gaussian outer product

We establish non-integrability for n = 1 and Q = -1 by Fubini reduction to 1/t
near the unit circle, and evaluate the expectation for diagonal nonnegative Q via
coordinate reflection symmetry off the diagonal and Schwinger parameterization with
Fubini and Gaussian factorization on the diagonal.
-/

namespace OMA.mo_332393

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_332393

lemma integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have h_dom : Integrable (fun x : ℝ => (2 / a) * Real.exp (-(a / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq ha2).const_mul (2 / a)
  refine h_dom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have h_pos : 0 ≤ x ^ 2 * Real.exp (-a * x ^ 2) := by positivity
  rw [Real.norm_of_nonneg h_pos]
  have hexp : a / 2 * x ^ 2 + 1 ≤ Real.exp (a / 2 * x ^ 2) := Real.add_one_le_exp _
  have h1 : x ^ 2 ≤ (2 / a) * Real.exp (a / 2 * x ^ 2) := by
    have : x ^ 2 ≤ (2 / a) * (a / 2 * x ^ 2 + 1) := by
      have : (2 / a) * (a / 2 * x ^ 2 + 1) = x ^ 2 + 2 / a := by
        field_simp
      linarith [show (0 : ℝ) < 2 / a by positivity]
    exact le_trans this (mul_le_mul_of_nonneg_left hexp (by positivity))
  calc x ^ 2 * Real.exp (-a * x ^ 2)
      ≤ ((2 / a) * Real.exp (a / 2 * x ^ 2)) * Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (2 / a) * (Real.exp (a / 2 * x ^ 2) * Real.exp (-a * x ^ 2)) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

lemma integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = √(Real.pi / a) / (2 * a) := by
  let G : ℝ → ℝ := fun x => -x * Real.exp (-a * x ^ 2) / (2 * a)
  let G' : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-a * x ^ 2) - Real.exp (-a * x ^ 2) / (2 * a)
  have hderiv : ∀ x : ℝ, HasDerivAt G (G' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-a * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t ^ 2))
        (Real.exp (-a * x ^ 2) * (-a * (2 * x))) x := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -t * Real.exp (-a * t ^ 2))
        (-1 * Real.exp (-a * x ^ 2) + -x * (Real.exp (-a * x ^ 2) * (-a * (2 * x)))) x :=
      (hasDerivAt_id x).neg.mul h2
    have h4 : HasDerivAt G
        ((-1 * Real.exp (-a * x ^ 2) + -x * (Real.exp (-a * x ^ 2) * (-a * (2 * x)))) / (2 * a)) x :=
      h3.div_const (2 * a)
    refine h4.congr_deriv ?_
    dsimp [G']
    field_simp
    ring
  have hInt : Integrable G' volume :=
    (integrable_sq_mul_exp_neg_mul_sq ha).sub ((integrable_exp_neg_mul_sq ha).div_const (2 * a))
  have h_bound : ∀ x : ℝ, x ≠ 0 → ‖G x‖ ≤ (1 / (2 * a ^ 2)) * |x|⁻¹ := by
    intro x hx
    dsimp [G]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 2 * a)]
    have hexp : a * x ^ 2 ≤ Real.exp (a * x ^ 2) := by
      linarith [Real.add_one_le_exp (a * x ^ 2)]
    have hpos : 0 < a * x ^ 2 := mul_pos ha (sq_pos_of_ne_zero hx)
    have h_inv : Real.exp (-a * x ^ 2) ≤ (a * x ^ 2)⁻¹ := by
      rw [show -a * x ^ 2 = -(a * x ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ hpos hexp
    calc |x| * Real.exp (-a * x ^ 2) / (2 * a)
        ≤ |x| * (a * x ^ 2)⁻¹ / (2 * a) := by
          gcongr
      _ = (1 / (2 * a ^ 2)) * |x|⁻¹ := by
          have hax : |x| ≠ 0 := abs_ne_zero.mpr hx
          rw [← sq_abs x]
          field_simp
  have h_abs_top : Filter.Tendsto (fun x : ℝ => |x|) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨max b 0, fun x hx =>
      le_trans (le_max_left b 0) (le_trans hx (le_abs_self x))⟩
  have h_abs_bot : Filter.Tendsto (fun x : ℝ => |x|) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b => Filter.eventually_atBot.mpr ⟨min (-b) 0, fun x hx => by
      have hx' : x ≤ -b := le_trans hx (min_le_left _ _)
      have : b ≤ -x := by linarith
      exact le_trans this (neg_le_abs x)⟩
  have htend_top : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have ht0 : Filter.Tendsto (fun x : ℝ => (1 / (2 * a ^ 2)) * |x|⁻¹) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp h_abs_top).const_mul (1 / (2 * a ^ 2))
      rwa [mul_zero] at h0
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [Filter.eventually_ne_atTop 0] with x hx
    exact h_bound x hx
  have htend_bot : Filter.Tendsto G Filter.atBot (nhds 0) := by
    have ht0 : Filter.Tendsto (fun x : ℝ => (1 / (2 * a ^ 2)) * |x|⁻¹) Filter.atBot (nhds 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp h_abs_bot).const_mul (1 / (2 * a ^ 2))
      rwa [mul_zero] at h0
    refine squeeze_zero_norm' ?_ ht0
    filter_upwards [Filter.eventually_ne_atBot 0] with x hx
    exact h_bound x hx
  have h_eq0 : ∫ x : ℝ, G' x = 0 := by
    rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hInt htend_bot htend_top, sub_self]
  have h_split : ∫ x : ℝ, G' x =
      (∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2)) - ∫ x : ℝ, Real.exp (-a * x ^ 2) / (2 * a) :=
    integral_sub (integrable_sq_mul_exp_neg_mul_sq ha)
      ((integrable_exp_neg_mul_sq ha).div_const (2 * a))
  rw [h_eq0] at h_split
  have h_rhs : ∫ x : ℝ, Real.exp (-a * x ^ 2) / (2 * a) = √(Real.pi / a) / (2 * a) := by
    rw [integral_div, integral_gaussian]
  linarith

lemma norm_sq_complex_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2) / Real.pi) volume := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have h_eq : (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2) / Real.pi) ∘
      Complex.measurableEquivRealProd.symm =
      fun p : ℝ × ℝ => (Real.exp (-a * p.1 ^ 2) / Real.pi) * Real.exp (-a * p.2 ^ 2) := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply]
    have hnorm : ‖({ re := x, im := y } : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_sq_complex_eq]
    rw [hnorm]
    have hexp : Real.exp (-a * (x ^ 2 + y ^ 2)) =
        Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [h_eq]
  exact ((integrable_exp_neg_mul_sq ha).div_const Real.pi).mul_prod (integrable_exp_neg_mul_sq ha)

lemma integral_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    ∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2) / Real.pi = a⁻¹ := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  have h_eq : (fun p : ℝ × ℝ => Real.exp (-a * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2) / Real.pi) =
      fun p : ℝ × ℝ => (Real.exp (-a * p.1 ^ 2) / Real.pi) * Real.exp (-a * p.2 ^ 2) := by
    ext ⟨x, y⟩
    simp only [Complex.measurableEquivRealProd_symm_apply]
    have hnorm : ‖({ re := x, im := y } : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_sq_complex_eq]
    rw [hnorm]
    have hexp : Real.exp (-a * (x ^ 2 + y ^ 2)) =
        Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [h_eq, Measure.volume_eq_prod,
    integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2) / Real.pi)
      (g := fun y : ℝ => Real.exp (-a * y ^ 2)),
    integral_div, integral_gaussian]
  have hsq : √(Real.pi / a) * √(Real.pi / a) = Real.pi / a :=
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le ha.le)
  calc (√(Real.pi / a) / Real.pi) * √(Real.pi / a)
      = (√(Real.pi / a) * √(Real.pi / a)) / Real.pi := by ring
    _ = (Real.pi / a) / Real.pi := by rw [hsq]
    _ = a⁻¹ := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp

lemma isProbabilityMeasure_standardCN : IsProbabilityMeasure standardCN := by
  refine ⟨?_⟩
  rw [standardCN, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_dens_eq : (fun a : ℂ => ENNReal.ofReal (Real.exp (-‖a‖ ^ 2) / Real.pi)) =
      fun a : ℂ => ENNReal.ofReal (Real.exp (-1 * ‖a‖ ^ 2) / Real.pi) := by
    ext z; simp
  have h_eq := ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_norm_sq one_pos)
    (Filter.Eventually.of_forall fun _ => by positivity)
  rw [h_dens_eq, ← h_eq]
  have h_int : ∫ z : ℂ, Real.exp (-1 * ‖z‖ ^ 2) / Real.pi = 1 := by
    rw [integral_exp_neg_mul_norm_sq one_pos, inv_one]
  simpa using congrArg ENNReal.ofReal h_int

lemma integral_exp_neg_mul_norm_sq_standardCN {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ℂ, Real.exp (-c * ‖z‖ ^ 2) ∂standardCN = (1 + c)⁻¹ := by
  have h_dens : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := by
    fun_prop
  have h_lt : ∀ᵐ z : ℂ ∂volume, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [standardCN, integral_withDensity_eq_integral_toReal_smul h_dens h_lt]
  have h_eq : (fun z : ℂ =>
      (ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)).toReal • Real.exp (-c * ‖z‖ ^ 2)) =
      fun z : ℂ => Real.exp (-(1 + c) * ‖z‖ ^ 2) / Real.pi := by
    ext z
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hexp : Real.exp (-‖z‖ ^ 2) * Real.exp (-c * ‖z‖ ^ 2) =
        Real.exp (-(1 + c) * ‖z‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (Real.exp (-‖z‖ ^ 2) / Real.pi) * Real.exp (-c * ‖z‖ ^ 2)
        = (Real.exp (-‖z‖ ^ 2) * Real.exp (-c * ‖z‖ ^ 2)) / Real.pi := by ring
      _ = Real.exp (-(1 + c) * ‖z‖ ^ 2) / Real.pi := by rw [hexp]
  rw [h_eq]
  exact integral_exp_neg_mul_norm_sq (by linarith)

lemma integrable_norm_sq_mul_exp_standardCN {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun z : ℂ => ‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2)) standardCN := by
  have h_dens : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := by
    fun_prop
  have h_lt : ∀ᵐ z : ℂ ∂volume, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [standardCN, integrable_withDensity_iff h_dens h_lt]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  set a : ℝ := 1 + c
  have ha : 0 < a := by linarith
  have h_eq : (fun z : ℂ =>
      (‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)).toReal) ∘
      Complex.measurableEquivRealProd.symm =
      fun p : ℝ × ℝ =>
        (p.1 ^ 2 * Real.exp (-a * p.1 ^ 2) / Real.pi) * Real.exp (-a * p.2 ^ 2) +
        (Real.exp (-a * p.1 ^ 2) / Real.pi) * (p.2 ^ 2 * Real.exp (-a * p.2 ^ 2)) := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply]
    have hnorm : ‖({ re := x, im := y } : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_sq_complex_eq]
    rw [hnorm, ENNReal.toReal_ofReal (by positivity)]
    have hexp : Real.exp (-c * (x ^ 2 + y ^ 2)) * Real.exp (-(x ^ 2 + y ^ 2)) =
        Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [a]
      ring
    calc ((x ^ 2 + y ^ 2) * Real.exp (-c * (x ^ 2 + y ^ 2))) *
          (Real.exp (-(x ^ 2 + y ^ 2)) / Real.pi)
        = (x ^ 2 + y ^ 2) * (Real.exp (-c * (x ^ 2 + y ^ 2)) *
          Real.exp (-(x ^ 2 + y ^ 2))) / Real.pi := by ring
      _ = (x ^ 2 + y ^ 2) * (Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2)) / Real.pi := by
          rw [hexp]
      _ = (x ^ 2 * Real.exp (-a * x ^ 2) / Real.pi) * Real.exp (-a * y ^ 2) +
          (Real.exp (-a * x ^ 2) / Real.pi) * (y ^ 2 * Real.exp (-a * y ^ 2)) := by ring
  rw [h_eq]
  have h1 : Integrable (fun p : ℝ × ℝ =>
      (p.1 ^ 2 * Real.exp (-a * p.1 ^ 2) / Real.pi) * Real.exp (-a * p.2 ^ 2)) volume :=
    ((integrable_sq_mul_exp_neg_mul_sq ha).div_const Real.pi).mul_prod
      (integrable_exp_neg_mul_sq ha)
  have h2 : Integrable (fun p : ℝ × ℝ =>
      (Real.exp (-a * p.1 ^ 2) / Real.pi) * (p.2 ^ 2 * Real.exp (-a * p.2 ^ 2))) volume :=
    ((integrable_exp_neg_mul_sq ha).div_const Real.pi).mul_prod
      (integrable_sq_mul_exp_neg_mul_sq ha)
  exact h1.add h2

lemma integral_norm_sq_mul_exp_standardCN {c : ℝ} (hc : 0 ≤ c) :
    ∫ z : ℂ, ‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2) ∂standardCN = (1 + c)⁻¹ * (1 + c)⁻¹ := by
  have h_dens : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi)) := by
    fun_prop
  have h_lt : ∀ᵐ z : ℂ ∂volume, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2) / Real.pi) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [standardCN, integral_withDensity_eq_integral_toReal_smul h_dens h_lt]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  set a : ℝ := 1 + c
  have ha : 0 < a := by linarith
  have h_eq : (fun p : ℝ × ℝ =>
      (ENNReal.ofReal (Real.exp (-‖Complex.measurableEquivRealProd.symm p‖ ^ 2) / Real.pi)).toReal •
        (‖Complex.measurableEquivRealProd.symm p‖ ^ 2 *
          Real.exp (-c * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2))) =
      fun p : ℝ × ℝ =>
        (p.1 ^ 2 * Real.exp (-a * p.1 ^ 2) / Real.pi) * Real.exp (-a * p.2 ^ 2) +
        (Real.exp (-a * p.1 ^ 2) / Real.pi) * (p.2 ^ 2 * Real.exp (-a * p.2 ^ 2)) := by
    ext ⟨x, y⟩
    simp only [Complex.measurableEquivRealProd_symm_apply, smul_eq_mul]
    have hnorm : ‖({ re := x, im := y } : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_sq_complex_eq]
    rw [hnorm, ENNReal.toReal_ofReal (by positivity)]
    have hexp : Real.exp (-(x ^ 2 + y ^ 2)) * Real.exp (-c * (x ^ 2 + y ^ 2)) =
        Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [a]
      ring
    calc (Real.exp (-(x ^ 2 + y ^ 2)) / Real.pi) *
          ((x ^ 2 + y ^ 2) * Real.exp (-c * (x ^ 2 + y ^ 2)))
        = (x ^ 2 + y ^ 2) * (Real.exp (-(x ^ 2 + y ^ 2)) *
          Real.exp (-c * (x ^ 2 + y ^ 2))) / Real.pi := by ring
      _ = (x ^ 2 + y ^ 2) * (Real.exp (-a * x ^ 2) * Real.exp (-a * y ^ 2)) / Real.pi := by
          rw [hexp]
      _ = (x ^ 2 * Real.exp (-a * x ^ 2) / Real.pi) * Real.exp (-a * y ^ 2) +
          (Real.exp (-a * x ^ 2) / Real.pi) * (y ^ 2 * Real.exp (-a * y ^ 2)) := by ring
  rw [h_eq, Measure.volume_eq_prod]
  have h1 : Integrable (fun p : ℝ × ℝ =>
      (p.1 ^ 2 * Real.exp (-a * p.1 ^ 2) / Real.pi) * Real.exp (-a * p.2 ^ 2))
      (volume.prod volume) :=
    ((integrable_sq_mul_exp_neg_mul_sq ha).div_const Real.pi).mul_prod
      (integrable_exp_neg_mul_sq ha)
  have h2 : Integrable (fun p : ℝ × ℝ =>
      (Real.exp (-a * p.1 ^ 2) / Real.pi) * (p.2 ^ 2 * Real.exp (-a * p.2 ^ 2)))
      (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq ha).div_const Real.pi).mul_prod
      (integrable_sq_mul_exp_neg_mul_sq ha)
  rw [integral_add h1 h2,
    integral_prod_mul (f := fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2) / Real.pi)
      (g := fun y : ℝ => Real.exp (-a * y ^ 2)),
    integral_prod_mul (f := fun x : ℝ => Real.exp (-a * x ^ 2) / Real.pi)
      (g := fun y : ℝ => y ^ 2 * Real.exp (-a * y ^ 2)),
    integral_div, integral_div,
    integral_sq_mul_exp_neg_mul_sq ha, integral_gaussian]
  have hsq : √(Real.pi / a) * √(Real.pi / a) = Real.pi / a :=
    Real.mul_self_sqrt (div_nonneg Real.pi_pos.le ha.le)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ha0 : a ≠ 0 := ha.ne'
  calc (√(Real.pi / a) / (2 * a) / Real.pi) * √(Real.pi / a) +
        (√(Real.pi / a) / Real.pi) * (√(Real.pi / a) / (2 * a))
      = (√(Real.pi / a) * √(Real.pi / a)) / (a * Real.pi) := by ring
    _ = (Real.pi / a) / (a * Real.pi) := by rw [hsq]
    _ = a⁻¹ * a⁻¹ := by field_simp

lemma measurePreserving_neg_standardCN :
    MeasurePreserving (fun w : ℂ => -w) standardCN standardCN := by
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, standardCN,
    withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs]
  rw [← lintegral_indicator (hs.preimage measurable_neg), ← lintegral_indicator hs]
  have hneg := Measure.measurePreserving_neg (volume : Measure ℂ)
  rw [← hneg.lintegral_comp (Measurable.indicator (by fun_prop) hs)]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ (-·) ⁻¹' s
  · have hwn : -w ∈ s := hw
    simp [hwn, norm_neg]
  · have hwn : -w ∉ s := hw
    simp [hwn]

lemma part1 :
    ¬ ∀ (n : ℕ) (_ : 0 < n) (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n),
      Integrable (entry Q i j) (vectorCN n) := by
  intro h_all
  let Q : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (-1 : ℂ)
  have h_int := h_all 1 one_pos Q 0 0
  have : IsProbabilityMeasure standardCN := isProbabilityMeasure_standardCN
  have h_eval : MeasurePreserving (Function.eval (0 : Fin 1)) (vectorCN 1) standardCN :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => standardCN) 0
  let f : ℂ → ℂ := fun w => w * star w / (1 - w * star w)
  have hf_eq : entry Q 0 0 = f ∘ Function.eval (0 : Fin 1) := by
    ext z
    simp [entry, Q, f, sub_eq_add_neg, mul_comm]
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hf_int : Integrable f standardCN :=
    (h_eval.integrable_comp hf_meas.aestronglyMeasurable).mp (hf_eq ▸ h_int)
  have hfnorm_int : Integrable (fun w : ℂ => ‖f w‖) standardCN := hf_int.norm
  have h_dens : Measurable (fun w : ℂ => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi)) := by
    fun_prop
  have h_lt : ∀ᵐ w : ℂ ∂volume, ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [standardCN, integrable_withDensity_iff h_dens h_lt] at hfnorm_int
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at hfnorm_int
  let g : ℝ × ℝ → ℝ := fun p =>
    ‖f ({ re := p.1, im := p.2 } : ℂ)‖ * (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) / Real.pi)
  have hg_eq : (fun w : ℂ =>
      ‖f w‖ * (ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi)).toReal) ∘
      Complex.measurableEquivRealProd.symm = g := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_apply, g]
    have hnorm : ‖({ re := x, im := y } : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [norm_sq_complex_eq]
    rw [hnorm, ENNReal.toReal_ofReal (by positivity)]
  rw [hg_eq, Measure.volume_eq_prod] at hfnorm_int
  have hae : ∀ᵐ x : ℝ ∂volume, Integrable (fun y : ℝ => g (x, y)) volume :=
    hfnorm_int.prod_right_ae
  have h_ex : ∃ x ∈ Ioo (0 : ℝ) (1 / 2), Integrable (fun y : ℝ => g (x, y)) volume := by
    by_contra h_none
    push Not at h_none
    have h_null : volume (Ioo (0 : ℝ) (1 / 2)) = 0 :=
      measure_mono_null (fun x hx => h_none x hx) hae
    rw [Real.volume_Ioo] at h_null
    norm_num at h_null
  obtain ⟨x, hx_Ioo, hx_int⟩ := h_ex
  set y₀ : ℝ := √(1 - x ^ 2)
  have hx2_lt : x ^ 2 < 1 := by nlinarith [hx_Ioo.1, hx_Ioo.2]
  have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr (by linarith)
  have hy₀_sq : y₀ ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hy₀_lt_one : y₀ < 1 := by
    have : y₀ ^ 2 < 1 ^ 2 := by nlinarith [hx_Ioo.1]
    exact (sq_lt_sq₀ hy₀_pos.le zero_le_one).mp this
  have h_intOn_g : IntegrableOn (fun y : ℝ => g (x, y)) (Ioo y₀ (y₀ + 1 / 2)) volume :=
    hx_int.integrableOn
  set c₀ : ℝ := Real.exp (-3) / (3 * Real.pi)
  have hc₀_pos : 0 < c₀ := by positivity
  have h_intOn_inv : IntegrableOn (fun y : ℝ => (y - y₀)⁻¹) (Ioo y₀ (y₀ + 1 / 2)) volume := by
    have h_scaled : IntegrableOn (fun y : ℝ => c₀ * (y - y₀)⁻¹) (Ioo y₀ (y₀ + 1 / 2)) volume := by
      refine h_intOn_g.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy_gt : y₀ < y := hy.1
      have hy_lt : y < y₀ + 1 / 2 := hy.2
      have h_sub_pos : 0 < y - y₀ := sub_pos.mpr hy_gt
      have h_norm_eq : ‖c₀ * (y - y₀)⁻¹‖ = c₀ * (y - y₀)⁻¹ :=
        Real.norm_of_nonneg (by positivity)
      rw [h_norm_eq]
      have hw_mul : ({ re := x, im := y } : ℂ) * (starRingEnd ℂ) ({ re := x, im := y } : ℂ) =
          ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_apply]
        simp [sq]
      have hxy_gt : 1 < x ^ 2 + y ^ 2 := by
        have : y₀ ^ 2 < y ^ 2 := sq_lt_sq' (by linarith) hy_gt
        linarith
      have hxy_le : x ^ 2 + y ^ 2 ≤ 3 := by
        have hy_le : y ≤ 3 / 2 := by linarith
        nlinarith [hx_Ioo.1, hx_Ioo.2, hy₀_pos]
      have h_sub_xy : x ^ 2 + y ^ 2 - 1 = (y - y₀) * (y + y₀) := by
        linarith [hy₀_sq]
      have h_add_y : y + y₀ ≤ 3 := by linarith
      have hf_norm : ‖f ({ re := x, im := y } : ℂ)‖ = (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - 1) := by
        change ‖({ re := x, im := y } : ℂ) * (starRingEnd ℂ) ({ re := x, im := y } : ℂ) /
            (1 - ({ re := x, im := y } : ℂ) * (starRingEnd ℂ) ({ re := x, im := y } : ℂ))‖ =
          (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - 1)
        rw [hw_mul, show (1 : ℂ) - ((x ^ 2 + y ^ 2 : ℝ) : ℂ) =
            ((-(x ^ 2 + y ^ 2 - 1) : ℝ) : ℂ) by push_cast; ring]
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      have hf_ge : 1 / (3 * (y - y₀)) ≤ ‖f ({ re := x, im := y } : ℂ)‖ := by
        rw [hf_norm]
        have h1 : 1 ≤ x ^ 2 + y ^ 2 := hxy_gt.le
        have h2 : x ^ 2 + y ^ 2 - 1 ≤ 3 * (y - y₀) := by
          rw [h_sub_xy]
          nlinarith
        calc 1 / (3 * (y - y₀))
            ≤ 1 / (x ^ 2 + y ^ 2 - 1) := by gcongr
          _ ≤ (x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2 - 1) := by gcongr
      have hexp_ge : Real.exp (-3) ≤ Real.exp (-(x ^ 2 + y ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      dsimp [g, c₀]
      calc (Real.exp (-3) / (3 * Real.pi)) * (y - y₀)⁻¹
          = (1 / (3 * (y - y₀))) * (Real.exp (-3) / Real.pi) := by field_simp
        _ ≤ ‖f ({ re := x, im := y } : ℂ)‖ * (Real.exp (-(x ^ 2 + y ^ 2)) / Real.pi) := by
            gcongr
    have h_inv_scaled := h_scaled.const_mul c₀⁻¹
    refine h_inv_scaled.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
  have h_intv : IntervalIntegrable (fun y : ℝ => (y - y₀)⁻¹) volume y₀ (y₀ + 1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr h_intOn_inv
  have h_shift : IntervalIntegrable (fun t : ℝ => (t - (-y₀) - y₀)⁻¹) volume
      (y₀ + -y₀) ((y₀ + 1 / 2) + -y₀) :=
    h_intv.comp_sub_right (-y₀)
  have h_inv_intv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 (1 / 2) := by
    convert h_shift using 1
    · ext t; congr 1; ring
    · simp
    · simp
  have h_absurd := intervalIntegrable_inv_iff.mp h_inv_intv
  rcases h_absurd with h_eq | h_not_mem
  · norm_num at h_eq
  · exact h_not_mem (by rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num)

lemma diag_denom_eq {n : ℕ} (lam : Fin n → ℝ) (z : Fin n → ℂ) :
    1 + ∑ k, star (z k) * ∑ l, (Matrix.diagonal (fun k => (lam k : ℂ))) k l * z l =
      ((1 + ∑ k, lam k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl.symm])
    (fun hk => absurd (Finset.mem_univ k) hk)]
  simp only [Matrix.diagonal_apply_eq]
  have h_mul : star (z k) * ((lam k : ℂ) * z k) =
      (lam k : ℂ) * (z k * (starRingEnd ℂ) (z k)) := by
    change (starRingEnd ℂ) (z k) * ((lam k : ℂ) * z k) = _
    ring
  rw [h_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

end OMA.mo_332393

theorem OMA.solution : type_of% @OMA.S_mo_332393.main := by
  refine ⟨OMA.mo_332393.part1, ?_⟩
  intro n lam hlam i j Q
  have : MeasureTheory.IsProbabilityMeasure OMA.S_mo_332393.standardCN :=
    OMA.mo_332393.isProbabilityMeasure_standardCN
  have : MeasureTheory.IsProbabilityMeasure (OMA.S_mo_332393.vectorCN n) := by
    dsimp [OMA.S_mo_332393.vectorCN]
    infer_instance
  have h_norm_sq_int : MeasureTheory.Integrable (fun w : ℂ => ‖w‖ ^ 2)
      OMA.S_mo_332393.standardCN := by
    simpa using OMA.mo_332393.integrable_norm_sq_mul_exp_standardCN le_rfl
  have h_coord_int : ∀ m : Fin n,
      MeasureTheory.Integrable (fun z : Fin n → ℂ => ‖z m‖ ^ 2)
        (OMA.S_mo_332393.vectorCN n) := by
    intro m
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => OMA.S_mo_332393.standardCN)
      m).integrable_comp_of_integrable h_norm_sq_int
  have h_denom_ge : ∀ z : Fin n → ℂ, 1 ≤ 1 + ∑ k, lam k * ‖z k‖ ^ 2 := by
    intro z
    have hsum : 0 ≤ ∑ k, lam k * ‖z k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hlam k) (sq_nonneg _)
    linarith
  have h_entry_eq : ∀ z : Fin n → ℂ,
      OMA.S_mo_332393.entry Q i j z =
        z i * star (z j) / ((1 + ∑ k, lam k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    dsimp [OMA.S_mo_332393.entry]
    congr 1
    exact OMA.mo_332393.diag_denom_eq lam z
  have h_meas_entry : Measurable (OMA.S_mo_332393.entry Q i j) := by
    have : OMA.S_mo_332393.entry Q i j =
        fun z => z i * star (z j) / ((1 + ∑ k, lam k * ‖z k‖ ^ 2 : ℝ) : ℂ) :=
      funext h_entry_eq
    rw [this]
    fun_prop
  have h_int_entry : MeasureTheory.Integrable (OMA.S_mo_332393.entry Q i j)
      (OMA.S_mo_332393.vectorCN n) := by
    refine ((h_coord_int i).add (h_coord_int j)).mono' h_meas_entry.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [h_entry_eq z, norm_div, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h_denom_ge z])]
    have h1 : ‖z i‖ * ‖z j‖ / (1 + ∑ k, lam k * ‖z k‖ ^ 2) ≤ ‖z i‖ * ‖z j‖ :=
      div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h_denom_ge z)
    have h2 : ‖z i‖ * ‖z j‖ ≤ ‖z i‖ ^ 2 + ‖z j‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]
    exact le_trans h1 h2
  refine ⟨h_int_entry, ?_⟩
  split_ifs with hij
  · subst hij
    have h_real_eq : ∀ z : Fin n → ℂ,
        OMA.S_mo_332393.entry Q i i z =
          ((‖z i‖ ^ 2 / (1 + ∑ k, lam k * ‖z k‖ ^ 2) : ℝ) : ℂ) := by
      intro z
      rw [h_entry_eq z]
      change z i * (starRingEnd ℂ) (z i) / ((1 + ∑ k, lam k * ‖z k‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    simp_rw [h_real_eq]
    have h_int_coe :
        (∫ z : Fin n → ℂ, ((‖z i‖ ^ 2 / (1 + ∑ k, lam k * ‖z k‖ ^ 2) : ℝ) : ℂ)
          ∂OMA.S_mo_332393.vectorCN n) =
          ((∫ z : Fin n → ℂ, ‖z i‖ ^ 2 / (1 + ∑ k, lam k * ‖z k‖ ^ 2)
            ∂OMA.S_mo_332393.vectorCN n : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [h_int_coe]
    congr 1
    let D : (Fin n → ℂ) → ℝ := fun z => 1 + ∑ k, lam k * ‖z k‖ ^ 2
    have hD_pos : ∀ z, 0 < D z := fun z => by linarith [h_denom_ge z]
    have h_schwinger : ∀ c : ℝ, 0 < c →
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * c) = c⁻¹ := by
      intro c hc
      have h_eq : (fun t : ℝ => Real.exp (-t * c)) = fun t : ℝ => Real.exp (-c * t) := by
        ext t; ring_nf
      rw [h_eq, integral_exp_mul_Ioi (by linarith) 0]
      simp [div_eq_mul_inv]
    have h_point : ∀ z : Fin n → ℂ,
        ‖z i‖ ^ 2 / D z =
          ∫ t in Set.Ioi (0 : ℝ), ‖z i‖ ^ 2 * Real.exp (-t * D z) := by
      intro z
      rw [MeasureTheory.integral_const_mul, h_schwinger (D z) (hD_pos z), div_eq_mul_inv]
    have h_int_eq :
        (∫ z : Fin n → ℂ, ‖z i‖ ^ 2 / (1 + ∑ k, lam k * ‖z k‖ ^ 2)
          ∂OMA.S_mo_332393.vectorCN n) =
          ∫ z : Fin n → ℂ, (∫ t in Set.Ioi (0 : ℝ), ‖z i‖ ^ 2 * Real.exp (-t * D z))
            ∂OMA.S_mo_332393.vectorCN n :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h_point)
    rw [h_int_eq]
    let μ : MeasureTheory.Measure (Fin n → ℂ) := OMA.S_mo_332393.vectorCN n
    let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
    have : MeasureTheory.SFinite μ := show MeasureTheory.SFinite (OMA.S_mo_332393.vectorCN n) by
      infer_instance
    have : MeasureTheory.SFinite ν :=
      show MeasureTheory.SFinite (MeasureTheory.volume.restrict (Set.Ioi 0)) by infer_instance
    let H : (Fin n → ℂ) → ℝ → ℝ := fun z t => ‖z i‖ ^ 2 * Real.exp (-t * D z)
    have hH_meas : Measurable (Function.uncurry H) := by
      dsimp [H, D]
      fun_prop
    have h_exp_int : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-t)) ν := by
      change MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) MeasureTheory.volume
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    have h_prod_int : MeasureTheory.Integrable
        (fun p : (Fin n → ℂ) × ℝ => ‖p.1 i‖ ^ 2 * Real.exp (-p.2)) (μ.prod ν) :=
      (h_coord_int i).mul_prod h_exp_int
    have hH_int : MeasureTheory.Integrable (Function.uncurry H) (μ.prod ν) := by
      refine h_prod_int.mono' hH_meas.aestronglyMeasurable ?_
      have h_snd_pos : ∀ᵐ p : (Fin n → ℂ) × ℝ ∂(μ.prod ν), p.2 ∈ Set.Ioi (0 : ℝ) :=
        (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
          (MeasureTheory.ae_restrict_mem measurableSet_Ioi)
      filter_upwards [h_snd_pos] with p hp
      have hp_pos : 0 < p.2 := hp
      have h_nn : 0 ≤ H p.1 p.2 := by dsimp [H]; positivity
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg h_nn]
      dsimp [H]
      have h_le : -p.2 * D p.1 ≤ -p.2 := by nlinarith [h_denom_ge p.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_le) (sq_nonneg _)
    change ∫ z : Fin n → ℂ, (∫ t : ℝ, H z t ∂ν) ∂μ =
      ∫ t : ℝ, Real.exp (-t) * ((1 + t * lam i)⁻¹ * ∏ k, (1 + t * lam k)⁻¹) ∂ν
    rw [MeasureTheory.integral_integral_swap hH_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht_nonneg : 0 ≤ t := ht.le
    let g : Fin n → ℂ → ℝ := fun k w =>
      if k = i then ‖w‖ ^ 2 * Real.exp (-t * lam k * ‖w‖ ^ 2)
      else Real.exp (-t * lam k * ‖w‖ ^ 2)
    have h_prod_eq : ∀ z : Fin n → ℂ,
        H z t = Real.exp (-t) * ∏ k : Fin n, g k (z k) := by
      intro z
      dsimp [H, D]
      have hexp1 : Real.exp (-t * (1 + ∑ k, lam k * ‖z k‖ ^ 2)) =
          Real.exp (-t) * Real.exp (∑ k, -(t * lam k * ‖z k‖ ^ 2)) := by
        rw [← Real.exp_add]
        congr 1
        rw [Finset.sum_neg_distrib]
        ring_nf
        simp [Finset.mul_sum, mul_assoc]
      rw [hexp1, Real.exp_sum]
      have h_prod_g : ∏ k : Fin n, g k (z k) =
          ‖z i‖ ^ 2 * ∏ k : Fin n, Real.exp (-(t * lam k * ‖z k‖ ^ 2)) := by
        have h_ite : (fun k : Fin n => g k (z k)) = fun k =>
            (if k = i then ‖z k‖ ^ 2 else 1) * Real.exp (-(t * lam k * ‖z k‖ ^ 2)) := by
          ext k
          dsimp [g]
          split_ifs with hk <;> ring_nf
        rw [h_ite, Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp
      rw [h_prod_g]
      ring
    simp_rw [h_prod_eq]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    dsimp [μ, OMA.S_mo_332393.vectorCN]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    have h_factor : ∀ k : Fin n,
        ∫ w : ℂ, g k w ∂OMA.S_mo_332393.standardCN =
          if k = i then (1 + t * lam i)⁻¹ * (1 + t * lam i)⁻¹ else (1 + t * lam k)⁻¹ := by
      intro k
      have hk_nn : 0 ≤ t * lam k := mul_nonneg ht_nonneg (hlam k)
      dsimp [g]
      split_ifs with hk
      · subst hk
        rw [show (fun w : ℂ => ‖w‖ ^ 2 * Real.exp (-t * lam k * ‖w‖ ^ 2)) =
            fun w : ℂ => ‖w‖ ^ 2 * Real.exp (-(t * lam k) * ‖w‖ ^ 2) by ext w; ring_nf]
        exact OMA.mo_332393.integral_norm_sq_mul_exp_standardCN hk_nn
      · rw [show (fun w : ℂ => Real.exp (-t * lam k * ‖w‖ ^ 2)) =
            fun w : ℂ => Real.exp (-(t * lam k) * ‖w‖ ^ 2) by ext w; ring_nf]
        exact OMA.mo_332393.integral_exp_neg_mul_norm_sq_standardCN hk_nn
    simp_rw [h_factor]
    have h_ite_prod : (fun k : Fin n =>
        if k = i then (1 + t * lam i)⁻¹ * (1 + t * lam i)⁻¹ else (1 + t * lam k)⁻¹) =
        fun k => (if k = i then (1 + t * lam i)⁻¹ else 1) * (1 + t * lam k)⁻¹ := by
      ext k
      split_ifs with hk <;> simp [hk]
    rw [h_ite_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  · let σ : (Fin n → ℂ) → (Fin n → ℂ) := fun z k => if k = i then -z k else z k
    have h_mp_coord : ∀ k : Fin n, MeasureTheory.MeasurePreserving
        (fun w : ℂ => if k = i then -w else w)
        OMA.S_mo_332393.standardCN OMA.S_mo_332393.standardCN := by
      intro k
      by_cases hk : k = i
      · simp only [hk, ↓reduceIte]
        exact OMA.mo_332393.measurePreserving_neg_standardCN
      · simp only [hk, ↓reduceIte]
        exact MeasureTheory.MeasurePreserving.id _
    have h_mp_σ : MeasureTheory.MeasurePreserving σ
        (OMA.S_mo_332393.vectorCN n) (OMA.S_mo_332393.vectorCN n) :=
      MeasureTheory.measurePreserving_pi _ _ h_mp_coord
    have h_eq_neg : ∀ z : Fin n → ℂ,
        OMA.S_mo_332393.entry Q i j (σ z) = -OMA.S_mo_332393.entry Q i j z := by
      intro z
      rw [h_entry_eq (σ z), h_entry_eq z]
      have hσi : σ z i = -z i := by simp [σ]
      have hσj : σ z j = z j := by simp [σ, Ne.symm hij]
      have h_sum : ∑ k, lam k * ‖σ z k‖ ^ 2 = ∑ k, lam k * ‖z k‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [σ]
        split_ifs <;> simp
      rw [hσi, hσj, h_sum]
      ring
    have h_int_σ : ∫ z, OMA.S_mo_332393.entry Q i j (σ z) ∂OMA.S_mo_332393.vectorCN n =
        ∫ z, OMA.S_mo_332393.entry Q i j z ∂OMA.S_mo_332393.vectorCN n := by
      let eσ : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
        { toFun := σ
          invFun := σ
          left_inv := fun z => by ext k; dsimp [σ]; split_ifs <;> simp
          right_inv := fun z => by ext k; dsimp [σ]; split_ifs <;> simp
          measurable_toFun := h_mp_σ.measurable
          measurable_invFun := h_mp_σ.measurable }
      exact h_mp_σ.integral_comp' (f := eσ) (OMA.S_mo_332393.entry Q i j)
    have h_neg_self : ∫ z, OMA.S_mo_332393.entry Q i j z ∂OMA.S_mo_332393.vectorCN n =
        -∫ z, OMA.S_mo_332393.entry Q i j z ∂OMA.S_mo_332393.vectorCN n := by
      calc ∫ z, OMA.S_mo_332393.entry Q i j z ∂OMA.S_mo_332393.vectorCN n
          = ∫ z, OMA.S_mo_332393.entry Q i j (σ z) ∂OMA.S_mo_332393.vectorCN n := h_int_σ.symm
        _ = ∫ z, -OMA.S_mo_332393.entry Q i j z ∂OMA.S_mo_332393.vectorCN n := by
            simp_rw [h_eq_neg]
        _ = -∫ z, OMA.S_mo_332393.entry Q i j z ∂OMA.S_mo_332393.vectorCN n :=
            MeasureTheory.integral_neg _
    exact CharZero.eq_neg_self_iff.mp h_neg_self
