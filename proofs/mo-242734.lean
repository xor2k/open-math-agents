import OMAStatements.S_mo_242734

/-!
The imaginary part of a subtracted Stieltjes transform gives the integral on the unit circle.
Its derivative on the positive real axis is a scaled beta integral.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_242734

private noncomputable def weight (a x : ℝ) : ℝ :=
  x ^ a / (1 + x) ^ 2

private lemma weight_integrable {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (weight a) (Ioi 0) := by
  have hm : Measurable (weight a) := by unfold weight; fun_prop
  have h₀ : IntegrableOn (weight a) (Ioc 0 1) := by
    refine (intervalIntegral.intervalIntegrable_rpow' ha.1).1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with x hx
    have hx₀ : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold weight; positivity), weight]
    exact div_le_self (Real.rpow_nonneg hx₀.le _) (by nlinarith)
  have h₁ : IntegrableOn (weight a) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := a - 2) (by linarith [ha.2])
      zero_lt_one).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold weight; positivity), weight,
      Real.rpow_sub hx₀, Real.rpow_two]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx₀.le _) (sq_pos_of_pos hx₀)
      (by nlinarith)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact h₀.union h₁

/-- A local lower bound for the denominator of the Stieltjes kernel. -/
private lemma local_lower_bound {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ w ∈ Metric.ball z ε, ∀ x : ℝ, 0 ≤ x → 1 + x ≤ C * ‖(x : ℂ) + w‖ := by
  obtain ⟨δ, hδ, hbound⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 ≤ x → δ ≤ ‖(x : ℂ) + z‖ := by
    rcases Complex.mem_slitPlane_iff.mp hz with h | h
    · refine ⟨z.re, h, fun x hx ↦ ?_⟩
      have hh := Complex.abs_re_le_norm ((x : ℂ) + z)
      simp only [Complex.add_re, Complex.ofReal_re, abs_of_nonneg (by positivity : 0 ≤ x + z.re)]
        at hh
      linarith
    · refine ⟨|z.im|, abs_pos.mpr h, fun x _ ↦ ?_⟩
      simpa using Complex.abs_im_le_norm ((x : ℂ) + z)
  let C := 1 + (1 + ‖z‖) / δ
  have hC : 0 < C := by dsimp [C]; positivity
  have hzbound (x : ℝ) (hx : 0 ≤ x) : 1 + x ≤ C * ‖(x : ℂ) + z‖ := by
    have ht : x ≤ ‖(x : ℂ) + z‖ + ‖z‖ := by
      simpa [Complex.norm_real, abs_of_nonneg hx, norm_neg] using
        norm_add_le ((x : ℂ) + z) (-z)
    have hh := mul_le_mul_of_nonneg_left (hbound x hx)
      (show 0 ≤ (1 + ‖z‖) / δ by positivity)
    rw [div_mul_cancel₀ _ hδ.ne'] at hh
    dsimp [C]
    linarith
  refine ⟨2 * C, (2 * C)⁻¹, by positivity, by positivity, ?_⟩
  intro w hw x hx
  have hdist : ‖z - w‖ < (2 * C)⁻¹ := by
    rw [← dist_eq_norm, dist_comm]
    exact hw
  have hsmall : C * ‖z - w‖ < 1 / 2 := by
    calc
      C * ‖z - w‖ < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left hdist hC
      _ = 1 / 2 := by field_simp
  have htriangle : ‖(x : ℂ) + z‖ ≤ ‖(x : ℂ) + w‖ + ‖z - w‖ := by
    simpa [show (x : ℂ) + w + (z - w) = (x : ℂ) + z by ring] using
      norm_add_le ((x : ℂ) + w) (z - w)
  have hh := mul_le_mul_of_nonneg_left htriangle hC.le
  nlinarith [hzbound x hx]

private lemma denominator_ne {C x : ℝ} {w : ℂ} (hx : 0 ≤ x)
    (h : 1 + x ≤ C * ‖(x : ℂ) + w‖) : (x : ℂ) + w ≠ 0 := by
  intro he
  rw [he, norm_zero, mul_zero] at h
  linarith

private lemma inverse_bound {C x : ℝ} {w : ℂ} (hx : 0 ≤ x)
    (h : 1 + x ≤ C * ‖(x : ℂ) + w‖) :
    ‖((x : ℂ) + w)⁻¹‖ ≤ C / (1 + x) := by
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀
    (norm_pos_iff.mpr (denominator_ne hx h)) (by linarith : 0 < 1 + x), one_mul]
  exact h

private noncomputable def resolvent (a : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (↑(x ^ a : ℝ) : ℂ) * (((x : ℂ) + z)⁻¹ - ((x : ℂ) + 1)⁻¹)

private noncomputable def squaredKernel (a : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (↑(x ^ a : ℝ) : ℂ) / ((x : ℂ) + z) ^ 2

private noncomputable def resolventIntegral (a : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), resolvent a z x

private noncomputable def squaredIntegral (a : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), squaredKernel a z x

private lemma resolvent_integrable {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (resolvent a z) (Ioi 0) := by
  obtain ⟨C, ε, _, hε, hb⟩ := local_lower_bound hz
  have hm : Measurable (resolvent a z) := by unfold resolvent; fun_prop
  refine ((weight_integrable ha).const_mul (‖1 - z‖ * C)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  have hx₀ : 0 < x := hx
  have H := hb z (Metric.mem_ball_self hε) x hx₀.le
  have hn := denominator_ne hx₀.le H
  have h1 : (x : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show x + 1 ≠ 0 by linarith)
  have he : ((x : ℂ) + z)⁻¹ - ((x : ℂ) + 1)⁻¹ =
      (1 - z) * ((x : ℂ) + z)⁻¹ * ((x : ℂ) + 1)⁻¹ := by
    field_simp
    ring
  have h1norm : ‖((x : ℂ) + 1)⁻¹‖ = (1 + x)⁻¹ := by
    rw [norm_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < x + 1), add_comm]
  rw [resolvent, he, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx₀.le _), h1norm]
  calc
    _ ≤ x ^ a * (‖1 - z‖ * (C / (1 + x)) * (1 + x)⁻¹) := by
      gcongr
      exact inverse_bound hx₀.le H
    _ = _ := by simp only [weight, div_eq_mul_inv, ← inv_pow]; ring

private lemma squared_norm_bound {a C x : ℝ} {z : ℂ} (hx : 0 < x)
    (h : 1 + x ≤ C * ‖(x : ℂ) + z‖) :
    ‖squaredKernel a z x‖ ≤ C ^ 2 * weight a x := by
  rw [squaredKernel, div_eq_mul_inv, ← inv_pow, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
  calc
    _ ≤ x ^ a * (C / (1 + x)) ^ 2 := by
      gcongr
      exact inverse_bound hx.le h
    _ = _ := by simp only [weight, div_eq_mul_inv, mul_pow, ← inv_pow]; ring

private lemma resolvent_hasDerivAt {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (resolventIntegral a) (-squaredIntegral a z) z := by
  obtain ⟨C, ε, _, hε, hb⟩ := local_lower_bound hz
  have hm (w : ℂ) : Measurable (resolvent a w) := by unfold resolvent; fun_prop
  have hm' : Measurable (fun x ↦ -squaredKernel a z x) := by unfold squaredKernel; fun_prop
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := resolvent a) (F' := fun w x ↦ -squaredKernel a w x)
    (μ := volume.restrict (Ioi (0 : ℝ))) (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall fun w ↦ (hm w).aestronglyMeasurable)
    (resolvent_integrable ha hz) hm'.aestronglyMeasurable ?_
    ((weight_integrable ha).const_mul (C ^ 2)) ?_
  · change HasDerivAt (fun w : ℂ ↦ ∫ x in Ioi (0 : ℝ), resolvent a w x)
      (-(∫ x in Ioi (0 : ℝ), squaredKernel a z x)) z
    rw [← integral_neg]
    exact he.2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    intro w hw
    rw [norm_neg]
    exact squared_norm_bound hx (hb w hw x hx.le)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
    intro w hw
    have hx₀ : 0 < x := hx
    have h := ((hasDerivAt_id w).const_add (x : ℂ)).inv
      (denominator_ne hx₀.le (hb w hw x hx₀.le))
    simpa [resolvent, squaredKernel, div_eq_mul_inv, Pi.inv_def, id] using
      (h.sub_const (((x : ℂ) + 1)⁻¹)).const_mul (↑(x ^ a : ℝ) : ℂ)

private noncomputable def normalizingIntegral (a : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), weight a x

private lemma squaredIntegral_ofReal (a : ℝ) {r : ℝ} (hr : 0 < r) :
    squaredIntegral a (r : ℂ) = (↑(r ^ (a - 1) : ℝ) : ℂ) * ↑(normalizingIntegral a) := by
  unfold squaredIntegral normalizingIntegral
  rw [← integral_complex_ofReal, ← integral_const_mul]
  have hs := integral_comp_mul_left_Ioi' (squaredKernel a (r : ℂ)) 0 hr
  rw [mul_zero, ← integral_smul] at hs
  rw [← hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx₀ : 0 < x := hx
  simp only [squaredKernel, weight, Complex.real_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [Real.mul_rpow hr.le hx₀.le, Real.rpow_sub hr, Real.rpow_one]
  have h₁ : 1 + x ≠ 0 := by linarith
  field_simp
  ring

private noncomputable def primitive (a : ℝ) (z : ℂ) : ℂ :=
  if a = 0 then Complex.log z else (z ^ (a : ℂ) - 1) / (a : ℂ)

private lemma primitive_hasDerivAt (a : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (primitive a) (z ^ ((a : ℂ) - 1)) z := by
  change HasDerivAt (fun w : ℂ ↦ primitive a w) _ _
  by_cases ha : a = 0
  · subst a
    simpa [primitive, Complex.cpow_neg] using Complex.hasDerivAt_log hz
  · have h := (((hasDerivAt_id z).cpow_const (c := (a : ℂ)) hz).sub_const 1).div_const
        (a : ℂ)
    simpa [primitive, ha, mul_comm, Complex.ofReal_ne_zero.mpr ha] using h

/-- The subtracted Stieltjes integral is determined by its derivative on the positive axis. -/
private lemma resolventIntegral_eq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    EqOn (resolventIntegral a) (fun z ↦ -(normalizingIntegral a : ℂ) * primitive a z)
      Complex.slitPlane := by
  let G : ℂ → ℂ := fun z ↦ -(normalizingIntegral a : ℂ) * primitive a z
  have hG {z : ℂ} (hz : z ∈ Complex.slitPlane) :=
    (primitive_hasDerivAt a hz).const_mul (-(normalizingIntegral a : ℂ))
  have hFdiff : DifferentiableOn ℂ (resolventIntegral a) Complex.slitPlane :=
    fun z hz ↦ (resolvent_hasDerivAt ha hz).differentiableAt.differentiableWithinAt
  have hGdiff : DifferentiableOn ℂ G Complex.slitPlane :=
    fun z hz ↦ (hG hz).differentiableAt.differentiableWithinAt
  have hpos : EqOn (fun r : ℝ ↦ resolventIntegral a (r : ℂ)) (fun r : ℝ ↦ G (r : ℂ))
      (Ioi 0) := by
    refine isOpen_Ioi.eqOn_of_deriv_eq (isPreconnected_Ioi (a := (0 : ℝ)))
      ?_ ?_ ?_ (show (1 : ℝ) ∈ Ioi 0 by norm_num) ?_
    · intro r hr
      have hd := (resolvent_hasDerivAt ha (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
      exact hd.differentiableAt.differentiableWithinAt
    · intro r hr
      have hd := (hG (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
      exact hd.differentiableAt.differentiableWithinAt
    · intro r hr
      have hr₀ : 0 < r := hr
      rw [(resolvent_hasDerivAt ha (Complex.ofReal_mem_slitPlane.mpr hr₀)).comp_ofReal.deriv,
        (hG (Complex.ofReal_mem_slitPlane.mpr hr₀)).comp_ofReal.deriv,
        squaredIntegral_ofReal a hr₀, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hr₀.le]
      ring
    · simp [G, resolventIntegral, resolvent, primitive, apply_ite]
  refine (hFdiff.analyticOnNhd Complex.isOpen_slitPlane).eqOn_of_preconnected_of_mem_closure
    (hGdiff.analyticOnNhd Complex.isOpen_slitPlane)
    (IsPathConnected.isConnected
      (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane)).isPreconnected
    (z₀ := 1) Complex.one_mem_slitPlane ?_
  have hcl : (1 : ℂ) ∈ closure (Complex.ofReal '' Ioi (1 : ℝ)) := by
    apply image_closure_subset_closure_image Complex.continuous_ofReal
    exact ⟨1, by rw [closure_Ioi]; exact self_mem_Ici, Complex.ofReal_one⟩
  apply closure_mono _ hcl
  rintro _ ⟨r, hr, rfl⟩
  have hr₁ : 1 < r := hr
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  refine ⟨hpos hr₀, ?_⟩
  simpa only [mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one, Complex.ofReal_inj]
    using hr₁.ne'

private lemma normalizingIntegral_beta (a : ℝ) :
    (normalizingIntegral a : ℂ) = Complex.betaIntegral ((a : ℂ) + 1) (1 - (a : ℂ)) := by
  let g : ℝ → ℝ := fun t ↦ t / (1 - t)
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt g ((1 - t) ^ 2)⁻¹ (Ioo 0 1) t := by
    have H := (hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1)
      (show 1 - t ≠ 0 by linarith [ht.2])
    apply HasDerivAt.hasDerivWithinAt
    convert H using 1
    all_goals first | rfl | simp [id, div_eq_mul_inv]
  have hi : InjOn g (Ioo (0 : ℝ) 1) := by
    intro x hx y hy he
    have h := (div_eq_div_iff (show 1 - x ≠ 0 by linarith [hx.2])
      (show 1 - y ≠ 0 by linarith [hy.2])).mp he
    linarith
  have himg : g '' Ioo (0 : ℝ) 1 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos ht.1 (sub_pos.mpr ht.2)
    · intro hx
      have hx₀ : 0 < x := hx
      have h₁ : 0 < 1 + x := by linarith
      refine ⟨x / (1 + x), ⟨div_pos hx₀ h₁, (div_lt_one h₁).mpr (by linarith)⟩, ?_⟩
      dsimp [g]
      field_simp
      ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg hi (weight a)
  rw [himg] at h
  unfold normalizingIntegral
  rw [h, ← integral_complex_ofReal, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht₀ : 0 < t := ht.1
  have hd : 0 < 1 - t := sub_pos.mpr ht.2
  simp only [add_sub_cancel_right, sub_sub_cancel_left,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht₀.le,
    ← Complex.ofReal_cpow hd.le, ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [smul_eq_mul, abs_of_nonneg (by positivity)]
  dsimp [weight, g]
  rw [Real.div_rpow ht₀.le hd.le, Real.rpow_neg hd.le]
  have he : 1 + t / (1 - t) = (1 - t)⁻¹ := by
    field_simp
    ring
  rw [he, inv_pow, div_inv_eq_mul]
  field_simp

private lemma sin_pi_mul_ne_zero {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (h : a ≠ 0) :
    Real.sin (Real.pi * a) ≠ 0 := by
  have hl : -Real.pi < Real.pi * a := by nlinarith [ha.1, Real.pi_pos]
  have hr : Real.pi * a < Real.pi := by nlinarith [ha.2, Real.pi_pos]
  intro hs
  have he := mul_eq_zero.mp ((Real.sin_eq_zero_iff_of_lt_of_lt hl hr).mp hs)
  exact h (he.resolve_left Real.pi_ne_zero)

private lemma normalizingIntegral_eq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (h : a ≠ 0) :
    normalizingIntegral a = a * Real.pi / Real.sin (Real.pi * a) := by
  have h₁ : 0 < ((a : ℂ) + 1).re := by simp; linarith [ha.1]
  have h₂ : 0 < (1 - (a : ℂ)).re := by simp; linarith [ha.2]
  have hΓ : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one _ one_ne_zero,
      Complex.Gamma_one, mul_one]
  apply Complex.ofReal_injective
  rw [normalizingIntegral_beta, Complex.betaIntegral_eq_Gamma_mul_div _ _ h₁ h₂,
    show (a : ℂ) + 1 + (1 - (a : ℂ)) = 2 by ring, hΓ, div_one,
    Complex.Gamma_add_one _ (Complex.ofReal_ne_zero.mpr h), mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub]
  push_cast
  ring

private lemma normalizingIntegral_zero : normalizingIntegral 0 = 1 := by
  apply Complex.ofReal_injective
  rw [normalizingIntegral_beta]
  simp [Complex.betaIntegral_eval_one_right (u := 1) (by simp)]

private noncomputable def unitPoint (b : ℝ) : ℂ :=
  Complex.exp ((↑(Real.pi * b) : ℂ) * Complex.I)

private lemma unitPoint_re (b : ℝ) : (unitPoint b).re = Real.cos (Real.pi * b) := by
  simp [unitPoint, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private lemma unitPoint_im (b : ℝ) : (unitPoint b).im = Real.sin (Real.pi * b) := by
  simp [unitPoint, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private lemma unitPoint_mem {b : ℝ} (hb : b ∈ Ioo (-1 : ℝ) 1) (h : b ≠ 0) :
    unitPoint b ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (unitPoint_im b ▸ sin_pi_mul_ne_zero hb h))

private lemma resolvent_im (a b x : ℝ) :
    (resolvent a (unitPoint b) x).im = -Real.sin (Real.pi * b) * integrand a b x := by
  have hn : Complex.normSq ((x : ℂ) + unitPoint b) =
      1 + 2 * x * Real.cos (Real.pi * b) + x ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add, unitPoint_re, unitPoint_im]
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * b)]
  simp only [resolvent, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.sub_im, Complex.inv_im, Complex.add_im, Complex.one_im, add_zero,
    neg_zero, zero_div, sub_zero, zero_add, unitPoint_im, hn, integrand]
  ring

private lemma primitive_im {b : ℝ} (hb : b ∈ Ioo (-1 : ℝ) 1) (hb₀ : b ≠ 0) (a : ℝ) :
    (primitive a (unitPoint b)).im =
      if a = 0 then Real.pi * b else Real.sin (Real.pi * a * b) / a := by
  have hlog : Complex.log (unitPoint b) = (↑(Real.pi * b) : ℂ) * Complex.I := by
    unfold unitPoint
    apply Complex.log_exp
    · simp [Complex.mul_im]
      nlinarith [hb.1, Real.pi_pos]
    · simp [Complex.mul_im]
      nlinarith [hb.2, Real.pi_pos]
  by_cases ha : a = 0
  · simp [primitive, ha, hlog, Complex.mul_im]
  · rw [primitive, if_neg ha, if_neg ha, Complex.div_ofReal_im, Complex.sub_im,
      Complex.one_im, sub_zero, Complex.cpow_def_of_ne_zero
        (Complex.slitPlane_ne_zero (unitPoint_mem hb hb₀)), hlog]
    simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]
    ring_nf

private lemma integrand_zero_right (a x : ℝ) : integrand a 0 x = weight a x := by
  simp only [integrand, weight, mul_zero, Real.cos_zero, mul_one]
  congr 1
  ring

private lemma f_zero_right (a : ℝ) : f a 0 = normalizingIntegral a := by
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun x _ ↦ integrand_zero_right a x

private lemma absolute_convergence {a b : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) :
    IntegrableOn (integrand a b) (Ioi 0) := by
  by_cases h : b = 0
  · subst b
    exact (weight_integrable ha).congr_fun (fun x _ ↦ (integrand_zero_right a x).symm)
      measurableSet_Ioi
  · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
      (neg_ne_zero.mpr (sin_pi_mul_ne_zero hb h))) (integrand a b)).mp
    have H : IntegrableOn (fun x ↦ (resolvent a (unitPoint b) x).im) (Ioi 0) :=
      (resolvent_integrable ha (unitPoint_mem hb h)).im
    exact H.congr_fun (fun x _ ↦ resolvent_im a b x) measurableSet_Ioi

private lemma f_mul_sin {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (hb₀ : b ≠ 0) :
    Real.sin (Real.pi * b) * f a b =
      normalizingIntegral a *
        (if a = 0 then Real.pi * b else Real.sin (Real.pi * a * b) / a) := by
  have hz := unitPoint_mem hb hb₀
  have hi : (resolventIntegral a (unitPoint b)).im = -Real.sin (Real.pi * b) * f a b := by
    have H : (∫ x in Ioi (0 : ℝ), (resolvent a (unitPoint b) x).im) =
        (resolventIntegral a (unitPoint b)).im := integral_im (resolvent_integrable ha hz)
    rw [← H, f, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ resolvent_im a b x)
  have he := congrArg Complex.im (resolventIntegral_eq ha hz)
  simp only [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, add_zero, hi, primitive_im hb hb₀] at he
  linarith

private lemma f_closed {a b : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1)
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) :
    f a b = Real.pi * Real.sin (Real.pi * a * b) /
      (Real.sin (Real.pi * a) * Real.sin (Real.pi * b)) := by
  have h := f_mul_sin ha hb hb₀
  rw [if_neg ha₀, normalizingIntegral_eq ha ha₀] at h
  have hs₁ := sin_pi_mul_ne_zero ha ha₀
  have hs₂ := sin_pi_mul_ne_zero hb hb₀
  apply (eq_div_iff (mul_ne_zero hs₁ hs₂)).mpr
  field_simp [hs₁, ha₀] at h
  rw [show Real.pi * b * a = Real.pi * a * b by ring] at h
  linear_combination h

private lemma f_axis {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (ha₀ : a ≠ 0) :
    f 0 a = f a 0 := by
  rw [f_zero_right, normalizingIntegral_eq ha ha₀, eq_div_iff (sin_pi_mul_ne_zero ha ha₀)]
  have h := f_mul_sin (a := 0) (by norm_num) ha ha₀
  simpa [normalizingIntegral_zero, mul_comm] using h

private lemma f_symmetric {a b : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (hb : b ∈ Ioo (-1 : ℝ) 1) : f a b = f b a := by
  by_cases ha₀ : a = 0
  · subst a
    by_cases hb₀ : b = 0
    · subst b
      rfl
    · exact f_axis hb hb₀
  by_cases hb₀ : b = 0
  · subst b
    exact (f_axis ha ha₀).symm
  rw [f_closed ha hb ha₀ hb₀, f_closed hb ha hb₀ ha₀,
    show Real.pi * a * b = Real.pi * b * a by ring,
    mul_comm (Real.sin (Real.pi * a)) (Real.sin (Real.pi * b))]

end OMA.S_mo_242734

open OMA.S_mo_242734 in
theorem OMA.solution : type_of% @OMA.S_mo_242734.main :=
  ⟨fun _ _ ↦ absolute_convergence, fun _ _ ↦ f_closed, fun _ _ ↦ f_symmetric⟩
