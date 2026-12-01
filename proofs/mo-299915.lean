import OMAStatements.S_mo_299915

open Complex MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate

namespace OMA.P_mo_299915

open OMA.S_mo_299915

private noncomputable abbrev positiveVolume : Measure ℝ :=
  volume.restrict (Ioi (0 : ℝ))

private noncomputable def weight (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹

private lemma weight_int : Integrable weight positiveVolume :=
  integrable_inv_one_add_sq.integrableOn

private lemma weight_pos (t : ℝ) : 0 < weight t := by
  unfold weight
  positivity

private lemma ae_pos : ∀ᵐ t : ℝ ∂positiveVolume, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

private lemma norm_denom (z : ℂ) (t : ℝ) :
    ‖z ^ 2 + (t : ℂ) ^ 2‖ = ‖z - I * t‖ * ‖z + I * t‖ := by
  rw [← norm_mul]
  congr 1
  linear_combination (t : ℂ)^2 * I_sq

private lemma denom_bound {z : ℂ} {t R δ : ℝ} (ht : 0 ≤ t) (hz : ‖z‖ ≤ R)
    (hδ : 0 < δ) (hm : δ ≤ ‖z - I * t‖) (hp : δ ≤ ‖z + I * t‖) :
    ‖(z ^ 2 + (t : ℂ) ^ 2)⁻¹‖ ≤ (1 + (1 + R) / δ)^2 * weight t := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hz
  have hI : ‖I * (t : ℂ)‖ = t := by simp [abs_of_nonneg ht]
  have h₁ : t ≤ ‖z - I*t‖ + R := by
    calc
      t = ‖z - (z - I*t)‖ := by rw [sub_sub_cancel, hI]
      _ ≤ ‖z‖ + ‖z - I*t‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have h₂ : t ≤ ‖z + I*t‖ + R := by
    calc
      t = ‖(z + I*t) - z‖ := by rw [add_sub_cancel_left, hI]
      _ ≤ ‖z + I*t‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  let D := 1 + (1 + R) / δ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have aux (a : ℝ) (ha : δ ≤ a) (hat : t ≤ a + R) : 1 + t ≤ D * a := by
    have := mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 + R) / δ by positivity)
    have he : (1 + R) / δ * δ = 1 + R := div_mul_cancel₀ _ hδ.ne'
    dsimp [D]
    rw [add_mul, one_mul]
    linarith
  have hh := mul_le_mul (aux _ hm h₁) (aux _ hp h₂) (by linarith : 0 ≤ 1 + t)
    (mul_nonneg hD (norm_nonneg _))
  have hd : 0 < ‖z - I*t‖ * ‖z + I*t‖ := mul_pos (hδ.trans_le hm) (hδ.trans_le hp)
  rw [norm_inv, norm_denom, weight, ← div_eq_mul_inv]
  rw [inv_eq_one_div, div_le_div_iff₀ hd (by positivity)]
  change 1 * (1 + t ^ 2) ≤ D ^ 2 * (‖z - I*t‖ * ‖z + I*t‖)
  nlinarith only [hh, ht]

private lemma abs_re_sub_le (z w : ℂ) : |z.re - w.re| ≤ dist z w := by
  rw [dist_eq_norm]
  exact Complex.abs_re_le_norm (z - w)

private lemma abs_im_sub_le (z w : ℂ) : |z.im - w.im| ≤ dist z w := by
  rw [dist_eq_norm]
  exact Complex.abs_im_le_norm (z - w)

/-- A locally dominated integral of holomorphic functions is holomorphic. -/
private lemma diff_integral {F : ℂ → ℝ → ℂ} {z : ℂ} {r : ℝ} {M : ℝ → ℝ}
    (hr : 0 < r) (hM : Integrable M positiveVolume)
    (hm : ∀ w, AEStronglyMeasurable (F w) positiveVolume)
    (hh : ∀ᵐ t ∂positiveVolume, DifferentiableOn ℂ (fun w => F w t) (ball z (2*r)))
    (hb : ∀ᵐ t ∂positiveVolume, ∀ w ∈ ball z (2*r), ‖F w t‖ ≤ M t) :
    DifferentiableAt ℂ (fun w => ∫ t, F w t ∂positiveVolume) z := by
  have hz : z ∈ ball z (2*r) := mem_ball_self (by positivity)
  have hI : Integrable (F z) positiveVolume :=
    hM.mono' (hm z) (hb.mono fun t ht => ht z hz)
  have hm' : AEStronglyMeasurable (fun t => deriv (fun w => F w t) z) positiveVolume := by
    let s (n : ℕ) : ℂ := z + (((n : ℝ) + 1)⁻¹ : ℝ)
    have hs0 : Tendsto s atTop (𝓝 z) := by
      have h := tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [s] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h).const_add z
    have hs : Tendsto s atTop (𝓝[≠] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hs0, Eventually.of_forall fun n => ?_⟩
      change z + (↑(((n : ℝ) + 1)⁻¹) : ℂ) ≠ z
      intro he
      have hn : (↑(((n : ℝ) + 1)⁻¹) : ℂ) = 0 := add_left_cancel (he.trans (add_zero z).symm)
      exact (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)) (Complex.ofReal_eq_zero.mp hn)
    apply AEMeasurable.aestronglyMeasurable
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n t =>
      slope (fun w => F w t) z (s n)) (fun n => ?_) ?_
    · simp only [slope_def_module]
      exact (aemeasurable_const (b := (s n - z)⁻¹)).smul
        ((hm (s n)).aemeasurable.sub (hm z).aemeasurable)
    · exact hh.mono fun t ht =>
        ((ht.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.tendsto_slope.comp hs)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr)
    (Eventually.of_forall hm) hI (F' := fun w t => deriv (fun v => F v t) w) hm' ?_
    (hM.const_mul (2/r)) ?_).2.differentiableAt
  · filter_upwards [hh, hb] with t ht htM w hw
    have hsub : ball w r ⊆ ball z (2*r) := by
      intro q hq
      simp only [mem_ball] at *
      exact (dist_triangle q w z).trans_lt (by linarith)
    have hwb := hsub (mem_ball_self hr)
    have hmaps : MapsTo (fun q => F q t) (ball w r) (closedBall (F w t) (2 * M t)) := by
      intro q hq
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [htM q (hsub hq), htM w hwb])
    convert Complex.norm_deriv_le_div_of_mapsTo_ball (ht.mono hsub) hmaps hr using 1
    ring
  · exact hh.mono fun t ht w hw =>
      (ht.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith : r ≤ 2*r) hw))).hasDerivAt

private lemma raw_meas {b : ℝ → ℂ} (hb : Measurable b) (z : ℂ) :
    Measurable (fun t : ℝ => b t / (z ^ 2 + (t : ℂ) ^ 2)) := by
  fun_prop

private lemma raw_local {b : ℝ → ℂ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, ‖b t‖ ≤ B) {z : ℂ} (hz : z.re ≠ 0) :
    Integrable (fun t : ℝ => b t / (z ^ 2 + (t : ℂ) ^ 2)) positiveVolume ∧
    DifferentiableAt ℂ (fun w => ∫ t : ℝ, b t / (w ^ 2 + (t : ℂ) ^ 2) ∂positiveVolume) z := by
  let δ := |z.re| / 2
  let R := ‖z‖ + δ
  let C := (1 + (1 + R) / δ)^2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hz)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 1 one_pos)
  have hgeo (w : ℂ) (hw : w ∈ ball z δ) (t : ℝ) :
      ‖w‖ ≤ R ∧ δ ≤ ‖w - I*t‖ ∧ δ ≤ ‖w + I*t‖ := by
    have hw' : ‖w - z‖ < δ := by simpa [dist_eq_norm] using hw
    have ha := (abs_re_sub_le z w).trans_lt (by rwa [dist_comm] : dist z w < δ)
    have hab := abs_sub_abs_le_abs_sub z.re w.re
    have hre : δ ≤ |w.re| := by dsimp [δ] at *; linarith
    have hR : ‖w‖ ≤ R := by
      have := norm_add_le (w-z) z
      rw [sub_add_cancel] at this
      dsimp [R]
      linarith
    exact ⟨hR, hre.trans (by simpa [mul_re] using abs_re_le_norm (w-I*t)),
      hre.trans (by simpa [mul_re] using abs_re_le_norm (w+I*t))⟩
  have hbd : ∀ᵐ t ∂positiveVolume, ∀ w ∈ ball z δ,
      ‖b t / (w ^ 2 + (t : ℂ)^2)‖ ≤ (B*C) * weight t := by
    filter_upwards [ae_pos] with t ht w hw
    obtain ⟨hR, hm, hp⟩ := hgeo w hw t
    rw [div_eq_mul_inv, norm_mul, mul_assoc]
    exact mul_le_mul (hB t ht) (denom_bound ht.le hR hδ hm hp) (norm_nonneg _) hB₀
  have hi := weight_int.const_mul (B*C)
  refine ⟨hi.mono' (raw_meas hb z).aestronglyMeasurable
      (hbd.mono fun t ht => ht z (mem_ball_self hδ)), ?_⟩
  have hr : 2 * (δ/2) = δ := by ring
  refine diff_integral (r := δ/2) (half_pos hδ) hi
    (fun w => (raw_meas hb w).aestronglyMeasurable) ?_ (by rwa [hr])
  filter_upwards [ae_pos] with t ht
  rw [hr]
  intro w hw
  obtain ⟨_, hm, hp⟩ := hgeo w hw t
  have hn : w ^ 2 + (t : ℂ)^2 ≠ 0 := by
    rw [← norm_pos_iff, norm_denom]
    exact mul_pos (hδ.trans_le hm) (hδ.trans_le hp)
  exact ((differentiableAt_const (c := b t)).div
    (show DifferentiableAt ℂ (fun q : ℂ => q ^ 2 + (t : ℂ)^2) w by fun_prop) hn).differentiableWithinAt

private lemma schwarz_int {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) {z : ℂ} (hz : z.re ≠ 0) :
    Integrable (fun t : ℝ => (b t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2)) positiveVolume :=
  (raw_local (Complex.measurable_ofReal.comp hb) (by simpa using hB) hz).1

private lemma schwarz_diff {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) {z : ℂ} (hz : z.re ≠ 0) :
    DifferentiableAt ℂ (schwarzIntegral b) z := by
  unfold schwarzIntegral
  exact DifferentiableAt.mul (by fun_prop)
    (raw_local (Complex.measurable_ofReal.comp hb) (by simpa using hB) hz).2

private lemma schwarz_one_real {x : ℝ} (hx : 0 < x) :
    schwarzIntegral (fun _ => 1) (x : ℂ) = 1 := by
  have he (t : ℝ) : (1 / (x ^ 2 + t ^ 2) : ℝ) =
      (x ^ 2)⁻¹ * (1 + (t * x⁻¹)^2)⁻¹ := by
    have h₁ : x ^ 2 + t ^ 2 ≠ 0 := by positivity
    have h₂ : 1 + (t * x⁻¹)^2 ≠ 0 := by positivity
    field_simp [hx.ne']
  unfold schwarzIntegral
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_one,
    ← Complex.ofReal_div, integral_complex_ofReal, he, integral_const_mul]
  rw [integral_comp_mul_right_Ioi (fun t : ℝ => (1 + t ^ 2)⁻¹) 0 (inv_pos.mpr hx)]
  simp only [zero_mul, inv_inv, smul_eq_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  have h : 2 * x / Real.pi * ((x ^ 2)⁻¹ * (x * (Real.pi / 2))) = 1 := by
    field_simp [Real.pi_ne_zero, hx.ne']
  exact_mod_cast h

private lemma schwarz_one {z : ℂ} (hz : 0 < z.re) :
    schwarzIntegral (fun _ => 1) z = 1 := by
  let U : Set ℂ := {w | 0 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (schwarzIntegral (fun _ => 1)) U := by
    intro w hw
    exact (schwarz_diff (B := 1) measurable_const (by simp)
      (ne_of_gt (show 0 < w.re from hw))).differentiableWithinAt
  have hc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hcl : (1 : ℂ) ∈ closure
      ({w | schwarzIntegral (fun _ => 1) w = (fun _ : ℂ => (1 : ℂ)) w} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((1 + ε/2 : ℝ) : ℂ), ⟨schwarz_one_real (by linarith), ?_⟩, ?_⟩
    · change ((1 + ε / 2 : ℝ) : ℂ) ≠ 1
      exact_mod_cast (show (1 + ε / 2 : ℝ) ≠ 1 by linarith)
    · rw [← Complex.ofReal_one, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : 1 - (1 + ε / 2) ≤ 0)]
      linarith
  exact hd.analyticOnNhd ho |>.eqOn_of_preconnected_of_mem_closure
    (fun _ _ => analyticAt_const) hc (show (1 : ℂ) ∈ U by simp [U]) hcl hz

private lemma schwarz_one_left {z : ℂ} (hz : z.re < 0) :
    schwarzIntegral (fun _ => 1) z = -1 := by
  have he := schwarz_one (z := -z) (by simpa using hz)
  have he' : schwarzIntegral (fun _ => 1) (-z) = -schwarzIntegral (fun _ => 1) z := by
    simp [schwarzIntegral, neg_div]
  rw [he'] at he
  linear_combination -he

private lemma schwarz_sub_parameter {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) {z : ℂ} (hz : z.re ≠ 0) (c : ℂ) :
    (2*z / (Real.pi : ℂ)) *
      (∫ t, ((b t : ℂ) - c) / (z ^ 2 + (t : ℂ) ^ 2) ∂positiveVolume) =
      schwarzIntegral b z - (c : ℂ) * schwarzIntegral (fun _ => 1) z := by
  have hi := schwarz_int hb hB hz
  have h1 := schwarz_int (b := fun _ => 1) (B := 1) measurable_const (by simp) hz
  have hc := h1.const_mul (c : ℂ)
  unfold schwarzIntegral
  simp only [sub_div]
  rw [integral_sub hi (by simpa [div_eq_mul_inv] using hc)]
  simp only [div_eq_mul_inv, Complex.ofReal_one, one_mul, integral_const_mul]
  ring

private lemma schwarz_sub_const {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) {z : ℂ} (hz : z.re ≠ 0) (c : ℝ) :
    schwarzIntegral (fun t => b t - c) z =
      schwarzIntegral b z - (c : ℂ) * schwarzIntegral (fun _ => 1) z := by
  simpa only [schwarzIntegral, Complex.ofReal_sub] using schwarz_sub_parameter hb hB hz c

private noncomputable def kernel (z : ℂ) (t : ℝ) : ℂ :=
  (2*z / (Real.pi : ℂ)) / (z ^ 2 + (t : ℂ)^2)

private lemma kernel_re_nonneg {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    0 ≤ (kernel z t).re := by
  have hm : z - I*t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [mul_re, hz.ne'] at this
  have hp : z + I*t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [mul_re, hz.ne'] at this
  have hfactor : z ^ 2 + (t : ℂ)^2 = (z - I*t) * (z + I*t) := by
    linear_combination (t : ℂ)^2 * I_sq
  have hk : kernel z t = (Real.pi : ℂ)⁻¹ * ((z - I*t)⁻¹ + (z + I*t)⁻¹) := by
    rw [kernel, hfactor]
    field_simp [hm, hp, show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    ring
  rw [hk, ← Complex.ofReal_inv, Complex.re_ofReal_mul, add_re, Complex.inv_re, Complex.inv_re]
  simp only [sub_re, add_re, mul_re, I_re, I_im, ofReal_im, ofReal_re, zero_mul,
    mul_zero, sub_zero, add_zero]
  exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (add_nonneg (div_nonneg hz.le (normSq_nonneg _)) (div_nonneg hz.le (normSq_nonneg _)))

private lemma schwarz_as_re_integral {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) {z : ℂ} (hz : z.re ≠ 0) :
    (schwarzIntegral b z).re = ∫ t, (kernel z t).re * b t ∂positiveVolume := by
  have hi := (schwarz_int hb hB hz).const_mul (2*z / (Real.pi : ℂ))
  unfold schwarzIntegral
  rw [← integral_const_mul]
  calc
    _ = ∫ t : ℝ, (2*z / (Real.pi : ℂ) * ((b t : ℂ) /
        (z ^ 2 + (t : ℂ)^2))).re ∂positiveVolume := (integral_re hi).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change (2*z / (Real.pi : ℂ) * ((b t : ℂ) / (z ^ 2 + (t : ℂ)^2))).re =
          (kernel z t).re * b t
        rw [kernel, ← Complex.re_mul_ofReal]
        congr 1
        ring

private lemma schwarz_real_integrable {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) {z : ℂ} (hz : z.re ≠ 0) :
    Integrable (fun t => (kernel z t).re * b t) positiveVolume := by
  refine ((schwarz_int hb hB hz).const_mul (2*z / (Real.pi : ℂ))).re.congr
    (Eventually.of_forall fun t => ?_)
  simp only [RCLike.re_eq_complex_re]
  rw [← Complex.re_mul_ofReal, kernel]
  congr 1
  ring

private lemma schwarz_mono {b c : ℝ → ℝ} {B C : ℝ}
    (hb : Measurable b) (hB : ∀ t > 0, |b t| ≤ B)
    (hc : Measurable c) (hC : ∀ t > 0, |c t| ≤ C)
    (hle : ∀ t > 0, b t ≤ c t) {z : ℂ} (hz : 0 < z.re) :
    (schwarzIntegral b z).re ≤ (schwarzIntegral c z).re := by
  rw [schwarz_as_re_integral hb hB hz.ne', schwarz_as_re_integral hc hC hz.ne']
  exact integral_mono_ae (schwarz_real_integrable hb hB hz.ne')
    (schwarz_real_integrable hc hC hz.ne')
    (ae_pos.mono fun t ht => mul_le_mul_of_nonneg_left (hle t ht) (kernel_re_nonneg hz t))

private lemma schwarz_le_zero {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) (h₀ : ∀ t > 0, b t ≤ 0) {z : ℂ} (hz : 0 < z.re) :
    (schwarzIntegral b z).re ≤ 0 := by
  simpa [schwarzIntegral] using
    schwarz_mono hb hB (c := fun _ => 0) (C := 0) measurable_const (by simp) h₀ hz

private lemma schwarz_ge_const {b : ℝ → ℝ} {B L : ℝ} (hb : Measurable b)
    (hB : ∀ t > 0, |b t| ≤ B) (hL : ∀ t > 0, L ≤ b t) {z : ℂ} (hz : 0 < z.re) :
    L ≤ (schwarzIntegral b z).re := by
  have he : schwarzIntegral (fun _ => L) z = (L : ℂ) := by
    unfold schwarzIntegral
    simp only [div_eq_mul_inv, integral_const_mul]
    rw [mul_left_comm]
    have h := schwarz_one hz
    unfold schwarzIntegral at h
    simpa [div_eq_mul_inv] using congrArg (fun w : ℂ => (L : ℂ) * w) h
  have hm := schwarz_mono (b := fun _ => L) (B := |L|) measurable_const
    (fun _ _ => le_rfl) hb hB hL hz
  simpa only [he, ofReal_re] using hm

private noncomputable def ray (h : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (I * (h : ℂ)) * w

private lemma cos_pos_of_angle {h : ℝ} (h₀ : 0 < h) (hh : h < Real.pi / 2) :
    0 < Real.cos h :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hh⟩

private lemma ray_re (h x : ℝ) : (ray h (x : ℂ)).re = x * Real.cos h := by
  simp [ray, Complex.exp_re, Complex.mul_re, Complex.mul_im, mul_comm]

private noncomputable def scalarStep (u : ℝ) : ℝ :=
  Real.log ((1 + Real.exp (2*u)) / 2) / 2

private lemma scalarStep_mono : Monotone scalarStep := by
  intro u v huv
  unfold scalarStep
  gcongr

private lemma scalarStep_zero : scalarStep 0 = 0 := by
  norm_num [scalarStep]

private lemma scalarStep_lb (u : ℝ) : -1 ≤ scalarStep u := by
  have he : 0 < 1 + Real.exp (2*u) := by positivity
  have hlog : 0 ≤ Real.log (1 + Real.exp (2*u)) :=
    Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hlog₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [scalarStep, Real.log_div he.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

private lemma continuous_scalarStep : Continuous scalarStep := by
  unfold scalarStep
  exact (Continuous.log (by fun_prop) (fun _ => by positivity)).div_const _

private lemma schwarz_measurable {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (schwarzIntegral b) := by
  have hm : Measurable (fun p : ℂ × ℝ =>
      (b p.2 : ℂ) / (p.1 ^ 2 + (p.2 : ℂ)^2)) := by fun_prop
  unfold schwarzIntegral
  exact (by fun_prop : Measurable (fun z : ℂ => 2*z / (Real.pi : ℂ))).mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := positiveVolume)).measurable

private lemma boundaryStep_measurable (h : ℝ) {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (boundaryStep h b) :=
  continuous_scalarStep.measurable.comp <| (by fun_prop : Measurable fun x : ℝ =>
    -(x * Real.cos h)).add (Complex.measurable_re.comp <|
      (schwarz_measurable hb).comp (by unfold ray; fun_prop : Measurable fun x : ℝ =>
        ray h (x : ℂ)))

private noncomputable def iterateData (h : ℝ) (n : ℕ) : ℝ → ℝ :=
  Nat.iterate (boundaryStep h) n (fun _ => 0)

private lemma iterateData_succ (h : ℝ) (n : ℕ) :
    iterateData h (n+1) = boundaryStep h (iterateData h n) :=
  Function.iterate_succ_apply' _ _ _

private lemma iterateData_measurable (h : ℝ) (n : ℕ) : Measurable (iterateData h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact iterateData_succ h n ▸ boundaryStep_measurable h ih

private lemma abs_le_one_of_bounds {y : ℝ} (hy : -1 ≤ y ∧ y ≤ 0) : |y| ≤ 1 :=
  abs_le.mpr ⟨hy.1, hy.2.trans zero_le_one⟩

private lemma iterateData_bounds {h : ℝ} (hc : 0 < Real.cos h) (n : ℕ) {x : ℝ}
    (hx : 0 < x) : -1 ≤ iterateData h n x ∧ iterateData h n x ≤ 0 := by
  induction n generalizing x with
  | zero => exact ⟨by norm_num [iterateData], le_rfl⟩
  | succ n ih =>
    rw [iterateData_succ]
    have hz : 0 < (ray h (x : ℂ)).re := by rw [ray_re]; positivity
    have hu := schwarz_le_zero (iterateData_measurable h n)
      (fun t ht => abs_le_one_of_bounds (ih ht)) (fun t ht => (ih ht).2) hz
    change -1 ≤ scalarStep (-(x * Real.cos h) + (schwarzIntegral (iterateData h n)
      (ray h x)).re) ∧ scalarStep (-(x * Real.cos h) + (schwarzIntegral (iterateData h n)
      (ray h x)).re) ≤ 0
    have huv : -(x * Real.cos h) + (schwarzIntegral (iterateData h n) (ray h x)).re ≤ 0 :=
      add_nonpos (neg_nonpos.mpr (mul_nonneg hx.le hc.le)) hu
    exact ⟨scalarStep_lb _, (scalarStep_mono huv).trans_eq scalarStep_zero⟩

private lemma iterateData_antitone {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    Antitone (fun n => iterateData h n x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing x with
  | zero => exact (iterateData_bounds hc 1 hx).2
  | succ n ih =>
    rw [iterateData_succ h (n+1), iterateData_succ h n]
    have hz : 0 < (ray h (x : ℂ)).re := by rw [ray_re]; positivity
    have hmono := schwarz_mono (iterateData_measurable h (n+1))
      (fun t ht => abs_le_one_of_bounds (iterateData_bounds hc (n+1) ht))
      (iterateData_measurable h n)
      (fun t ht => abs_le_one_of_bounds (iterateData_bounds hc n ht))
      (fun t ht => ih ht) hz
    change scalarStep (-(x*Real.cos h) +
      (schwarzIntegral (boundaryStep h (iterateData h n)) (ray h x)).re)
      ≤ scalarStep (-(x*Real.cos h) + (schwarzIntegral (iterateData h n) (ray h x)).re)
    rw [← iterateData_succ]
    exact scalarStep_mono (add_le_add_right hmono _)

private lemma boundaryData_measurable (h : ℝ) : Measurable (boundaryData h) :=
  Measurable.iInf (iterateData_measurable h)

private lemma boundaryData_bounds {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    -1 ≤ boundaryData h x ∧ boundaryData h x ≤ 0 := by
  have hl : ∀ y ∈ range (fun n => iterateData h n x), -1 ≤ y := by
    rintro y ⟨n, rfl⟩
    exact (iterateData_bounds hc n hx).1
  exact ⟨le_csInf (range_nonempty _) hl, csInf_le ⟨-1, hl⟩ (mem_range_self 0)⟩

private lemma iterateData_tendsto {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => iterateData h n x) atTop (𝓝 (boundaryData h x)) := by
  apply tendsto_atTop_ciInf (iterateData_antitone hc hx)
  exact ⟨-1, by rintro _ ⟨n, rfl⟩; exact (iterateData_bounds hc n hx).1⟩

private lemma schwarz_iterate_tendsto {h : ℝ} (hc : 0 < Real.cos h) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n => (schwarzIntegral (iterateData h n) z).re) atTop
      (𝓝 (schwarzIntegral (boundaryData h) z).re) := by
  simp_rw [schwarz_as_re_integral (iterateData_measurable h _)
    (fun t ht => abs_le_one_of_bounds (iterateData_bounds hc _ ht)) hz.ne',
    schwarz_as_re_integral (boundaryData_measurable h)
    (fun t ht => abs_le_one_of_bounds (boundaryData_bounds hc ht)) hz.ne']
  have hi : Integrable (fun t => (kernel z t).re) positiveVolume := by
    simpa using schwarz_real_integrable (b := fun _ => 1) (B := 1)
      measurable_const (by simp) hz.ne'
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi ?_ ?_
  · have hm : Measurable (fun t => (kernel z t).re) := by unfold kernel; fun_prop
    exact (hm.mul (iterateData_measurable h n)).aestronglyMeasurable
  · intro n
    filter_upwards [ae_pos] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (kernel_re_nonneg hz t)]
    exact mul_le_of_le_one_right (kernel_re_nonneg hz t)
      (abs_le_one_of_bounds (iterateData_bounds hc n ht))
  · exact ae_pos.mono fun t ht => (iterateData_tendsto hc ht).const_mul _

/-- Positivity of the real Schwarz kernel makes the iteration decrease, and dominated
convergence gives the boundary equation at its limit. -/
private lemma boundaryData_fixed {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    boundaryData h x = boundaryStep h (boundaryData h) x := by
  have hz : 0 < (ray h (x : ℂ)).re := by rw [ray_re]; positivity
  have h₁ := (iterateData_tendsto hc hx).comp (tendsto_add_atTop_nat 1)
  have h₂ := continuous_scalarStep.continuousAt.tendsto.comp
    ((schwarz_iterate_tendsto hc hz).const_add (-(x*Real.cos h)))
  apply tendsto_nhds_unique h₁
  simpa only [Function.comp_def, iterateData_succ, boundaryStep, scalarStep, ray] using h₂

private lemma schwarz_conj (b : ℝ → ℝ) (z : ℂ) :
    schwarzIntegral b (conj z) = conj (schwarzIntegral b z) := by
  simp [schwarzIntegral, div_eq_mul_inv, ← integral_conj, Complex.conj_ofNat]

private lemma schwarz_neg (b : ℝ → ℝ) (z : ℂ) :
    schwarzIntegral b (-z) = -schwarzIntegral b z := by
  simp [schwarzIntegral, neg_div]

private lemma schwarz_im_ofReal (b : ℝ → ℝ) (x : ℝ) :
    (schwarzIntegral b (x : ℂ)).im = 0 := by
  have he := congrArg Complex.im (schwarz_conj b (x : ℂ))
  simp only [conj_ofReal, conj_im] at he
  linarith

private lemma schwarz_re_imaginary (b : ℝ → ℝ) (x : ℝ) :
    (schwarzIntegral b (I * (x : ℂ))).re = 0 := by
  have he := congrArg Complex.re (schwarz_conj b (I * (x : ℂ)))
  simp only [map_mul, conj_I, conj_ofReal, neg_mul, schwarz_neg, neg_re, conj_re] at he
  linarith

private lemma boundaryData_abs {h : ℝ} (hc : 0 < Real.cos h) :
    ∀ x > 0, |boundaryData h x| ≤ 1 :=
  fun _ hx => abs_le_one_of_bounds (boundaryData_bounds hc hx)

private lemma exhibited_right {h : ℝ} (hc : 0 < Real.cos h) {z : ℂ} (hz : 0 < z.re) :
    exhibitedFunction h z = Complex.exp (-z + schwarzIntegral (boundaryData h) z) := by
  dsimp only [exhibitedFunction]
  rw [schwarz_sub_const (boundaryData_measurable h) (boundaryData_abs hc) hz.ne',
    schwarz_one hz, mul_one]
  congr 1
  ring

private lemma exhibited_real {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    (exhibitedFunction h (x : ℂ)).im = 0 := by
  rw [exhibited_right hc (by simpa using hx)]
  have he : (- (x : ℂ) + schwarzIntegral (boundaryData h) x).im = 0 := by
    simp [schwarz_im_ofReal]
  have hr : ((- (x : ℂ) + schwarzIntegral (boundaryData h) x).re : ℂ) =
      - (x : ℂ) + schwarzIntegral (boundaryData h) x := by
    simpa only [he, ofReal_zero, zero_mul, add_zero] using
      (Complex.re_add_im (- (x : ℂ) + schwarzIntegral (boundaryData h) x))
  rw [← hr]
  exact Complex.exp_ofReal_im _

private lemma exhibited_nonconstant {h : ℝ} (hc : 0 < Real.cos h) :
    ∃ z ∈ puncturedQuadrant, ∃ w ∈ puncturedQuadrant,
      exhibitedFunction h z ≠ exhibitedFunction h w := by
  have hex (x : ℝ) (hx : 0 < x) : (x : ℂ) ∈ puncturedQuadrant := by
    simp [puncturedQuadrant, arg_ofReal_of_nonneg hx.le, hx.ne']
    positivity
  refine ⟨((1 : ℝ) : ℂ), hex 1 one_pos, ((3 : ℝ) : ℂ), hex 3 (by norm_num), ?_⟩
  have h₁ := schwarz_ge_const (boundaryData_measurable h) (boundaryData_abs hc)
    (fun t ht => (boundaryData_bounds hc ht).1) (z := (1 : ℝ)) (by simp)
  have h₃ := schwarz_le_zero (boundaryData_measurable h) (boundaryData_abs hc)
    (fun t ht => (boundaryData_bounds hc ht).2) (z := (3 : ℝ)) (by norm_num)
  have hnorm (x : ℝ) (hx : 0 < x) :
      ‖exhibitedFunction h (x : ℂ)‖ =
        Real.exp (-x + (schwarzIntegral (boundaryData h) x).re) := by
    rw [exhibited_right hc (by simpa only [ofReal_re] using hx), Complex.norm_exp]
    simp
  intro he
  have hh := congrArg norm he
  rw [hnorm 1 one_pos, hnorm 3 (by norm_num)] at hh
  linarith [Real.exp_strictMono.injective hh]

private lemma exhibited_boundary {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    2 * ‖exhibitedFunction h (I * (x : ℂ))‖ ^ 2 =
      ‖exhibitedFunction h (ray h (x : ℂ))‖ ^ 2 + 1 := by
  have hz : 0 < (ray h (x : ℂ)).re := by rw [ray_re]; positivity
  have hleft : ‖exhibitedFunction h (I * (x : ℂ))‖ = Real.exp (boundaryData h x) := by
    simp [exhibitedFunction, Complex.norm_exp, mul_re, mul_im, schwarz_re_imaginary]
  rw [hleft, exhibited_right hc hz, Complex.norm_exp]
  simp only [add_re, neg_re, ray_re]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have hf := boundaryData_fixed hc hx
  change boundaryData h x = scalarStep
    (-(x * Real.cos h) + (schwarzIntegral (boundaryData h) (ray h x)).re) at hf
  conv_lhs => rw [hf]
  simp only [Nat.cast_ofNat, scalarStep]
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.exp_log (by positivity)]
  ring

private noncomputable def reflectedRay (h : ℝ) (w : ℂ) : ℂ :=
  conj (Complex.exp (I * (h : ℂ))) * w

/-- Averaging the two ray evaluations extends the real part in the boundary equation
from the real axis to a holomorphic function. -/
private noncomputable def stepArgument (h : ℝ) (w : ℂ) : ℂ :=
  let u := -(w * (Real.cos h : ℂ)) +
    (schwarzIntegral (boundaryData h) (ray h w) +
      schwarzIntegral (boundaryData h) (reflectedRay h w)) / 2
  (1 + Complex.exp (2 * u)) / 2

private noncomputable def complexData (h : ℝ) (w : ℂ) : ℂ :=
  Complex.log (stepArgument h w) / 2

private def rayDomain (h : ℝ) : Set ℂ :=
  {w | 0 < (ray h w).re ∧ 0 < (reflectedRay h w).re}

private lemma rayDomain_open (h : ℝ) : IsOpen (rayDomain h) := by
  have hr : Continuous (fun w : ℂ => (ray h w).re) := by unfold ray; fun_prop
  have hs : Continuous (fun w : ℂ => (reflectedRay h w).re) := by unfold reflectedRay; fun_prop
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hr).inter
    (isOpen_lt continuous_const hs)

private lemma stepArgument_diff {h : ℝ} (hc : 0 < Real.cos h) {w : ℂ}
    (hw : w ∈ rayDomain h) : DifferentiableAt ℂ (stepArgument h) w := by
  have hr : DifferentiableAt ℂ (fun q => schwarzIntegral (boundaryData h) (ray h q)) w :=
    (schwarz_diff (boundaryData_measurable h) (boundaryData_abs hc) hw.1.ne').comp w
      (by unfold ray; fun_prop)
  have hs : DifferentiableAt ℂ
      (fun q => schwarzIntegral (boundaryData h) (reflectedRay h q)) w :=
    (schwarz_diff (boundaryData_measurable h) (boundaryData_abs hc) hw.2.ne').comp w
      (by unfold reflectedRay; fun_prop)
  unfold stepArgument
  fun_prop

private noncomputable def dataDomain (h : ℝ) : Set ℂ :=
  rayDomain h ∩ stepArgument h ⁻¹' Complex.slitPlane

private lemma dataDomain_open {h : ℝ} (hc : 0 < Real.cos h) : IsOpen (dataDomain h) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hw => (stepArgument_diff hc hw).continuousAt.continuousWithinAt)
    (rayDomain_open h) Complex.isOpen_slitPlane

private lemma complexData_diff {h : ℝ} (hc : 0 < Real.cos h) {w : ℂ}
    (hw : w ∈ dataDomain h) : DifferentiableAt ℂ (complexData h) w :=
  ((Complex.differentiableAt_log hw.2).comp w (stepArgument_diff hc hw.1)).div_const _

private lemma reflectedRay_ofReal (h x : ℝ) :
    reflectedRay h (x : ℂ) = conj (ray h (x : ℂ)) := by
  simp [reflectedRay, ray]

private lemma stepArgument_ofReal (h x : ℝ) :
    stepArgument h (x : ℂ) =
      (((1 + Real.exp (2 * (-(x * Real.cos h) +
        (schwarzIntegral (boundaryData h) (ray h (x : ℂ))).re))) / 2 : ℝ) : ℂ) := by
  dsimp only [stepArgument]
  rw [reflectedRay_ofReal, schwarz_conj, ← Complex.re_eq_add_conj]
  push_cast [Complex.ofReal_exp]
  rfl

private lemma dataDomain_ofReal {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ∈ dataDomain h := by
  have hr : 0 < (ray h (x : ℂ)).re := by rw [ray_re]; positivity
  refine ⟨⟨hr, by simpa only [reflectedRay_ofReal, conj_re] using hr⟩, ?_⟩
  change stepArgument h (x : ℂ) ∈ Complex.slitPlane
  rw [stepArgument_ofReal, Complex.mem_slitPlane_iff, ofReal_re]
  exact Or.inl (by positivity)

private lemma complexData_ofReal {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    complexData h (x : ℂ) = (boundaryData h x : ℂ) := by
  have hf := boundaryData_fixed hc hx
  have hh : boundaryStep h (boundaryData h) x = scalarStep
      (-(x * Real.cos h) + (schwarzIntegral (boundaryData h) (ray h (x : ℂ))).re) := rfl
  rw [complexData, stepArgument_ofReal, hf, hh, scalarStep, ← ofReal_log (by positivity)]
  push_cast
  rfl

private noncomputable def axisIntegrand (b : ℝ → ℝ) (B : ℂ → ℂ) (w : ℂ) (t : ℝ) : ℂ :=
  ((b t : ℂ) - B w) / ((t : ℂ) ^ 2 - w ^ 2)

private noncomputable def regularizedIntegrand (b : ℝ → ℝ) (B : ℂ → ℂ) (w : ℂ)
    (t : ℝ) : ℂ :=
  if w = (t : ℂ) then deriv B w / (w + (t : ℂ)) else axisIntegrand b B w t

private lemma regularized_measurable {b : ℝ → ℝ} (hb : Measurable b) (B : ℂ → ℂ) (w : ℂ) :
    Measurable (regularizedIntegrand b B w) := by
  unfold regularizedIntegrand
  have hs : MeasurableSet {t : ℝ | w = (t : ℂ)} :=
    measurableSet_eq_fun measurable_const Complex.measurable_ofReal
  exact Measurable.ite hs (by fun_prop) (by unfold axisIntegrand; fun_prop)

private lemma rotated_denom (w : ℂ) (t : ℝ) :
    (I*w)^2 + (t : ℂ)^2 = (t : ℂ)^2 - w^2 := by
  rw [mul_pow, I_sq]
  ring

private lemma regularized_eq_dslope {b : ℝ → ℝ} {B : ℂ → ℂ} {w : ℂ} {t : ℝ}
    (hB : B (t : ℂ) = (b t : ℂ)) (hp : w + (t : ℂ) ≠ 0) :
    regularizedIntegrand b B w t = dslope B (t : ℂ) w / (w + (t : ℂ)) := by
  by_cases he : w = (t : ℂ)
  · subst w
    simp [regularizedIntegrand, dslope_same]
  · rw [regularizedIntegrand, if_neg he, axisIntegrand, dslope_of_ne _ he, slope_def_field, hB]
    have hd : (t : ℂ) ^ 2 - w ^ 2 = -((w - (t : ℂ)) * (w + (t : ℂ))) := by ring
    rw [hd]
    field_simp [sub_ne_zero.mpr he, hp]
    ring

private lemma differentiableAt_dslope_of_analytic {B : ℂ → ℂ} {v w : ℂ}
    (hw : AnalyticAt ℂ B w) : DifferentiableAt ℂ (dslope B v) w := by
  by_cases he : w = v
  · subst v
    obtain ⟨p, hp⟩ := hw
    exact hp.has_fpower_series_dslope_fslope.differentiableAt
  · exact (differentiableAt_dslope_of_ne he).2 hw.differentiableAt

private lemma norm_dslope_le {B : ℂ → ℂ} {u w : ℂ} {M : ℝ}
    (hu : ‖deriv B u‖ ≤ M) (huw : ‖B w - B u‖ ≤ M * ‖w-u‖) :
    ‖dslope B u w‖ ≤ M := by
  by_cases he : w = u
  · simpa only [he, dslope_same] using hu
  · rw [dslope_of_ne _ he, slope_def_field, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).2 huw

private lemma local_deriv_bounds {B : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hB : DifferentiableOn ℂ B V) {x : ℝ} (hx : 0 < x) (hxV : (x : ℂ) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ 4*r < x ∧ ball (x : ℂ) (4*r) ⊆ V ∧
      ∀ w ∈ ball (x : ℂ) (4*r),
        ‖B w‖ ≤ ‖B (x : ℂ)‖ + 1 ∧ ‖deriv B w‖ ≤ ‖deriv B (x : ℂ)‖ + 1 := by
  have ha := hB.analyticOnNhd hV (x : ℂ) hxV
  have h₁ := ha.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (lt_add_one ‖B (x : ℂ)‖))
  have h₂ := ha.deriv.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (lt_add_one ‖deriv B (x : ℂ)‖))
  have h₀ : ∀ᶠ w in 𝓝 (x : ℂ), w ∈ V := hV.mem_nhds hxV
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h₀.and (h₁.and h₂))
  let r := min (ε/4) (x/8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : 4*r ≤ ε := by linarith [min_le_left (ε/4) (x/8)]
  have hrx : 4*r < x := by linarith [min_le_right (ε/4) (x/8)]
  have hV' (w : ℂ) (hw : w ∈ ball (x : ℂ) (4*r)) :=
    hball ((mem_ball.mp hw).trans_le hrε)
  exact ⟨r, hr, hrx, fun w hw => (hV' w hw).1,
    fun w hw => ⟨(hV' w hw).2.1.le, (hV' w hw).2.2.le⟩⟩

/-- Replacing the value at the removable pole by the divided difference gives a
holomorphic integral near a point of the positive real axis. -/
private lemma regularized_diff {b : ℝ → ℝ} (hb : Measurable b)
    (hbound : ∀ t > 0, |b t| ≤ 1) {B : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hB : DifferentiableOn ℂ B V)
    (heq : ∀ t : ℝ, 0 < t → B (t : ℂ) = (b t : ℂ)) {x : ℝ} (hx : 0 < x)
    (hxV : (x : ℂ) ∈ V) :
    DifferentiableAt ℂ (fun w => ∫ t, regularizedIntegrand b B w t ∂positiveVolume) (x : ℂ) := by
  obtain ⟨r, hr, hrx, hsub, hbounds⟩ := local_deriv_bounds hV hB hx hxV
  let C := ‖B (x : ℂ)‖ + 1
  let M := ‖deriv B (x : ℂ)‖ + 1
  let R := x + 2*r
  let N := (M/r) * (1 + (x + 4*r)^2)
  let T := (1+C) * (1 + (1+R)/r)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsmall : ball (x : ℂ) (2*r) ⊆ ball (x : ℂ) (4*r) :=
    ball_subset_ball (by linarith)
  have ha (w : ℂ) (hw : w ∈ ball (x : ℂ) (4*r)) : AnalyticAt ℂ B w :=
    hB.analyticOnNhd hV w (hsub hw)
  have hplus (w : ℂ) (hw : w ∈ ball (x : ℂ) (2*r)) (t : ℝ) (ht : 0 < t) :
      r ≤ ‖w + (t : ℂ)‖ := by
    have hre := (abs_re_sub_le w (x : ℂ)).trans_lt (mem_ball.mp hw)
    rw [ofReal_re] at hre
    have hh : r ≤ (w + (t : ℂ)).re := by
      rw [add_re, ofReal_re]
      linarith [(abs_lt.mp hre).1]
    exact hh.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hfar (w : ℂ) (hw : w ∈ ball (x : ℂ) (2*r)) (t : ℝ)
      (ht : (t : ℂ) ∉ ball (x : ℂ) (4*r)) : r ≤ ‖w - (t : ℂ)‖ := by
    have ht' : 4*r ≤ dist (t : ℂ) (x : ℂ) := le_of_not_gt (fun h => ht (mem_ball.mpr h))
    have hh := ht'.trans (dist_triangle (t : ℂ) w (x : ℂ))
    rw [dist_comm (t : ℂ) w, dist_eq_norm w (t : ℂ)] at hh
    linarith [mem_ball.mp hw]
  have hR (w : ℂ) (hw : w ∈ ball (x : ℂ) (2*r)) : ‖I*w‖ ≤ R := by
    have hh := norm_add_le (w - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at hh
    have hw' := mem_ball.mp hw
    rw [dist_eq_norm] at hw'
    rw [norm_mul, norm_I, one_mul]
    dsimp [R]
    linarith
  have hplus_ne (w : ℂ) (hw : w ∈ ball (x : ℂ) (2*r)) (t : ℝ) (ht : 0 < t) :
      w + (t : ℂ) ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hplus w hw t ht))
  have hfar_ne (w : ℂ) (hw : w ∈ ball (x : ℂ) (2*r)) (t : ℝ)
      (ht : (t : ℂ) ∉ ball (x : ℂ) (4*r)) : w ≠ (t : ℂ) :=
    sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (hfar w hw t ht)))
  refine diff_integral hr (weight_int.const_mul (N+T))
    (fun w => (regularized_measurable hb B w).aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_pos] with t ht
    by_cases hnear : (t : ℂ) ∈ ball (x : ℂ) (4*r)
    · have hdiff : DifferentiableOn ℂ (fun w => dslope B (t : ℂ) w / (w + (t : ℂ)))
          (ball (x : ℂ) (2*r)) := by
        intro w hw
        exact ((differentiableAt_dslope_of_analytic (v := (t : ℂ)) (ha w (hsmall hw))).div
          (by fun_prop) (hplus_ne w hw t ht)).differentiableWithinAt
      exact hdiff.congr (fun w hw => regularized_eq_dslope (heq t ht) (hplus_ne w hw t ht))
    · have hdiff : DifferentiableOn ℂ (fun w => axisIntegrand b B w t)
          (ball (x : ℂ) (2*r)) := by
        intro w hw
        have hn : (t : ℂ)^2 - w^2 ≠ 0 := by
          rw [show (t : ℂ)^2 - w^2 = ((t : ℂ)-w) * (w + (t : ℂ)) by ring]
          exact mul_ne_zero (sub_ne_zero.mpr (hfar_ne w hw t hnear).symm) (hplus_ne w hw t ht)
        unfold axisIntegrand
        have hBW := (ha w (hsmall hw)).differentiableAt
        exact ((differentiableAt_const (c := (b t : ℂ))).sub hBW |>.div
          (by fun_prop) hn).differentiableWithinAt
      exact hdiff.congr (fun w hw => if_neg (hfar_ne w hw t hnear))
  · filter_upwards [ae_pos] with t ht w hw
    by_cases hnear : (t : ℂ) ∈ ball (x : ℂ) (4*r)
    · have hlip : ‖B w - B (t : ℂ)‖ ≤ M * ‖w - (t : ℂ)‖ :=
        (convex_ball (x : ℂ) (4*r)).norm_image_sub_le_of_norm_deriv_le
          (fun q hq => (ha q hq).differentiableAt) (fun q hq => (hbounds q hq).2)
          hnear (hsmall hw)
      have hds := norm_dslope_le (hbounds (t : ℂ) hnear).2 hlip
      have ht' : t ≤ x + 4*r := by
        have ht'' := mem_ball.mp hnear
        rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht''
        linarith [(abs_lt.mp ht'').2]
      have hsq : t^2 ≤ (x+4*r)^2 := by gcongr
      rw [regularized_eq_dslope (heq t ht) (hplus_ne w hw t ht), norm_div]
      calc
        _ ≤ M/r := div_le_div₀ hM hds hr (hplus w hw t ht)
        _ ≤ N * weight t := by
          rw [weight, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          dsimp [N]
          gcongr
        _ ≤ (N+T) * weight t :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hT) (weight_pos t).le
    · have hm : r ≤ ‖I*w - I*(t : ℂ)‖ := by
        rw [← mul_sub, norm_mul, norm_I, one_mul]
        exact hfar w hw t hnear
      have hp : r ≤ ‖I*w + I*(t : ℂ)‖ := by
        rw [← mul_add, norm_mul, norm_I, one_mul]
        exact hplus w hw t ht
      have hnum : ‖(b t : ℂ) - B w‖ ≤ 1+C := by
        have hbt : ‖(b t : ℂ)‖ ≤ 1 := by simpa using hbound t ht
        exact (norm_sub_le _ _).trans (add_le_add hbt (hbounds w (hsmall hw)).1)
      rw [regularizedIntegrand, if_neg (hfar_ne w hw t hnear), axisIntegrand,
        div_eq_mul_inv, norm_mul, ← rotated_denom]
      calc
        _ ≤ T * weight t := by
          dsimp [T]
          rw [mul_assoc]
          exact mul_le_mul hnum (denom_bound ht.le (hR w hw) hr hm hp) (norm_nonneg _)
            (add_nonneg zero_le_one hC)
        _ ≤ (N+T) * weight t :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN) (weight_pos t).le

private lemma rotated_re (w : ℂ) : (I*w).re = -w.im := by simp [mul_re]

private noncomputable def axisExtension (b : ℝ → ℝ) (B : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w.im < 0 then schwarzIntegral b (I*w)
  else if 0 < w.im then 2 * B w + schwarzIntegral b (I*w)
  else B w + (2*(I*w) / (Real.pi : ℂ)) * (∫ t, axisIntegrand b B w t ∂positiveVolume)

/-- The two half-plane formulas equal the same pole-subtracted integral. -/
private lemma axisExtension_eq_integral {b : ℝ → ℝ} (hb : Measurable b)
    (hbound : ∀ t > 0, |b t| ≤ 1) (B : ℂ → ℂ) (w : ℂ) :
    axisExtension b B w =
      B w + (2*(I*w) / (Real.pi : ℂ)) * (∫ t, regularizedIntegrand b B w t ∂positiveVolume) := by
  have hae : regularizedIntegrand b B w =ᵐ[positiveVolume] axisIntegrand b B w := by
    filter_upwards [Measure.ae_ne positiveVolume w.re] with t ht
    have hn : w ≠ (t : ℂ) := by
      intro he
      exact ht (by simpa only [ofReal_re] using (congrArg Complex.re he).symm)
    exact if_neg hn
  rw [integral_congr_ae hae]
  unfold axisExtension
  split_ifs with h₁ h₂
  · have hz : 0 < (I*w).re := by rw [rotated_re]; linarith
    have he := schwarz_sub_parameter hb hbound hz.ne' (B w)
    simp only [rotated_denom, schwarz_one hz, mul_one] at he
    rw [show (2*(I*w) / (Real.pi : ℂ)) * (∫ t, axisIntegrand b B w t ∂positiveVolume) =
      schwarzIntegral b (I*w) - B w from he]
    ring
  · have hz : (I*w).re < 0 := by rw [rotated_re]; linarith
    have he := schwarz_sub_parameter hb hbound hz.ne (B w)
    simp only [rotated_denom, schwarz_one_left hz, mul_neg, mul_one] at he
    rw [show (2*(I*w) / (Real.pi : ℂ)) * (∫ t, axisIntegrand b B w t ∂positiveVolume) =
      schwarzIntegral b (I*w) - -B w from he]
    ring
  · rfl

private lemma axisExtension_real {b : ℝ → ℝ} {B : ℂ → ℂ} {x : ℝ}
    (he : B (x : ℂ) = (b x : ℂ)) :
    axisExtension b B (x : ℂ) =
      (b x : ℂ) + schwarzIntegral (fun t => b t - b x) (I*(x : ℂ)) := by
  simp [axisExtension, axisIntegrand, schwarzIntegral, rotated_denom, ofReal_sub, he]

private lemma axisExtension_diff {b : ℝ → ℝ} (hb : Measurable b)
    (hbound : ∀ t > 0, |b t| ≤ 1) {B : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hB : DifferentiableOn ℂ B V)
    (heq : ∀ t : ℝ, 0 < t → B (t : ℂ) = (b t : ℂ)) {w : ℂ}
    (hw : w.im < 0 ∨ w ∈ V ∧ 0 < w.re) :
    DifferentiableAt ℂ (axisExtension b B) w := by
  have hd (hn : w.im ≠ 0) : DifferentiableAt ℂ (fun q => schwarzIntegral b (I*q)) w :=
    (schwarz_diff hb hbound (by rwa [rotated_re, neg_ne_zero])).comp w (by fun_prop)
  rcases lt_trichotomy w.im 0 with hneg | he | hpos
  · apply (hd hneg.ne).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds hneg)]
      with q hq
    exact if_pos hq
  · have hwV := hw.resolve_left (by rw [he]; exact lt_irrefl _)
    have hreal : (w.re : ℂ) = w := by
      apply Complex.ext <;> simp [he]
    have harg : (w.re : ℂ) ∈ V := hreal.symm ▸ hwV.1
    rw [← hreal]
    have hI := regularized_diff hb hbound hV hB heq hwV.2 harg
    have hb' := (hB (w.re : ℂ) harg).differentiableAt (hV.mem_nhds harg)
    rw [show axisExtension b B = fun q =>
      B q + (2*(I*q) / (Real.pi : ℂ)) * (∫ t, regularizedIntegrand b B q t ∂positiveVolume) from
      funext (axisExtension_eq_integral hb hbound B)]
    exact hb'.add ((show DifferentiableAt ℂ (fun q : ℂ => 2*(I*q) / (Real.pi : ℂ))
      (w.re : ℂ) by fun_prop).mul hI)
  · have hwV := (hw.resolve_left (not_lt_of_ge hpos.le)).1
    have hb' := (hB w hwV).differentiableAt (hV.mem_nhds hwV)
    apply ((hb'.const_mul (2 : ℂ)).add (hd hpos.ne')).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.tendsto.eventually (lt_mem_nhds hpos)]
      with q hq
    exact (if_neg (not_lt_of_ge hq.le)).trans (if_pos hq)

private lemma unrotate (z : ℂ) : I * (-I*z) = z := by
  rw [← mul_assoc, mul_neg, I_mul_I]
  simp

private lemma rotate_re (z : ℂ) : (-I*z).re = z.im := by simp [mul_re]

private lemma rotate_im (z : ℂ) : (-I*z).im = -z.re := by simp [mul_im]

private lemma exhibited_extension {h : ℝ} (hc : 0 < Real.cos h) :
    ∃ (U : Set ℂ) (g : ℂ → ℂ),
        IsOpen U ∧ puncturedQuadrant ⊆ U ∧ DifferentiableOn ℂ g U ∧
          EqOn g (exhibitedFunction h) puncturedQuadrant := by
  let W : Set ℂ := {w | w.im < 0} ∪ (dataDomain h ∩ {w | 0 < w.re})
  let U : Set ℂ := (fun z : ℂ => -I*z) ⁻¹' W
  let g : ℂ → ℂ := fun z =>
    Complex.exp (-z + axisExtension (boundaryData h) (complexData h) (-I*z))
  have hW : IsOpen W :=
    (isOpen_lt Complex.continuous_im continuous_const).union
      ((dataDomain_open hc).inter (isOpen_lt continuous_const Complex.continuous_re))
  have hU : IsOpen U := hW.preimage (by fun_prop : Continuous (fun z : ℂ => -I*z))
  have hCoords (z : ℂ) (hz : z ∈ puncturedQuadrant) : 0 ≤ z.re ∧ 0 ≤ z.im := by
    have him := arg_nonneg_iff.mp hz.2.1
    exact ⟨(arg_le_pi_div_two_iff.mp hz.2.2).resolve_right (not_lt_of_ge him), him⟩
  have hAxis (z : ℂ) (hz : z ∈ puncturedQuadrant) (hre : z.re = 0) :
      0 < z.im ∧ -I*z = (z.im : ℂ) := by
    have hI := (hCoords z hz).2
    have hne : z.im ≠ 0 := by
      intro he
      exact hz.1 (Complex.ext (by simpa using hre) (by simpa using he))
    exact ⟨lt_of_le_of_ne hI hne.symm,
      Complex.ext (by rw [rotate_re, ofReal_re]) (by rw [rotate_im, hre, neg_zero, ofReal_im])⟩
  refine ⟨U, g, hU, ?_, ?_, ?_⟩
  · intro z hz
    have hre := (hCoords z hz).1
    change -I*z ∈ W
    rcases hre.eq_or_lt with he | hp
    · obtain ⟨hx, hrot⟩ := hAxis z hz he.symm
      refine Or.inr ⟨hrot.symm ▸ dataDomain_ofReal hc hx, ?_⟩
      change 0 < (-I*z).re
      rwa [rotate_re]
    · exact Or.inl (by change (-I*z).im < 0; rw [rotate_im]; linarith)
  · intro z hz
    have hV := dataDomain_open hc
    have hB : DifferentiableOn ℂ (complexData h) (dataDomain h) :=
      fun _ hw => (complexData_diff hc hw).differentiableWithinAt
    have ha := axisExtension_diff (boundaryData_measurable h) (boundaryData_abs hc)
      hV hB (fun _ hx => complexData_ofReal hc hx) (w := -I*z) hz
    have hb := ha.comp z (by fun_prop : DifferentiableAt ℂ (fun q : ℂ => -I*q) z)
    exact ((differentiableAt_id.neg.add hb).cexp).differentiableWithinAt
  · intro z hz
    have hre := (hCoords z hz).1
    rcases hre.eq_or_lt with he | hp
    · obtain ⟨hx, hrot⟩ := hAxis z hz he.symm
      have hI : I*(z.im : ℂ) = z := by rw [← hrot, unrotate]
      dsimp only [g, exhibitedFunction]
      rw [hrot, axisExtension_real (complexData_ofReal hc hx), hI]
      congr 1
      ring
    · have hneg : (-I*z).im < 0 := by rw [rotate_im]; linarith
      dsimp only [g]
      rw [axisExtension, if_pos hneg, unrotate, exhibited_right hc hp]

end OMA.P_mo_299915

open OMA.P_mo_299915 in
theorem OMA.solution : type_of% @OMA.S_mo_299915.main := by
  intro h h₀ hh
  have hc := cos_pos_of_angle h₀ hh
  exact ⟨exhibited_extension hc, exhibited_nonconstant hc, fun _ => exhibited_real hc,
    fun _ => exhibited_boundary hc⟩
