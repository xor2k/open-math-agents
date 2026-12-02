import OMAStatements.S_mo_419683
import Mathlib

open MeasureTheory Real Set Filter
open scoped ContDiff Topology Interval

noncomputable section

namespace OMA.Mo419683

private def phase (x : ℝ) : ℂ := Complex.exp (-((x : ℂ) ^ 2) * Complex.I)

private lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [pow_two, Complex.mul_re]

private lemma phase_deriv (x : ℝ) :
    HasDerivAt phase (-2 * (x : ℂ) * Complex.I * phase x) x := by
  have h := ((((hasDerivAt_id x).ofReal_comp.pow 2).neg).mul_const Complex.I).cexp
  convert h using 1
  · rfl
  · simp [phase]
    ring

private lemma phase_cont : Continuous phase :=
  continuous_iff_continuousAt.mpr fun x => (phase_deriv x).continuousAt

/-- A quadratic oscillatory integral away from its stationary point. -/
private lemma tail_bound {A D : ℝ → ℝ} {a b M V : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hA : Continuous A) (hD : Continuous D)
    (hd : ∀ x ∈ Icc a b, HasDerivAt A (D x) x)
    (hM : ∀ x ∈ Icc a b, |A x| ≤ M) (hV : (∫ x in a..b, |D x|) ≤ V) :
    ‖∫ x in a..b, phase x * (A x : ℂ)‖ ≤ M/a + V/(2*a) := by
  let q (x : ℝ) : ℂ := (Complex.I / 2) * ((A x / x : ℝ) : ℂ)
  let q' (x : ℝ) : ℂ := (Complex.I / 2) * ((D x / x - A x / x^2 : ℝ) : ℂ)
  let p' (x : ℝ) : ℂ := -2 * (x : ℂ) * Complex.I * phase x
  have hn x (hx : x ∈ Icc a b) : x ≠ 0 := (ha.trans_le hx.1).ne'
  have hqc : ContinuousOn q (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hA.continuousOn.div continuousOn_id hn))
  have hq'c : ContinuousOn q' (Icc a b) :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      ((hD.continuousOn.div continuousOn_id hn).sub
        (hA.continuousOn.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hn x hx)))))
  have hp'c : Continuous p' :=
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul phase_cont
  have hqd x (hx : x ∈ Icc a b) : HasDerivAt q (q' x) x := by
    have h := (((hd x hx).div (hasDerivAt_id x) (hn x hx)).ofReal_comp).const_mul
      (Complex.I / 2)
    have he : D x / x - A x / x^2 = (D x * x - A x * 1) / x^2 := by
      field_simp [hn x hx]
    change HasDerivAt q ((Complex.I / 2) * ((D x / x - A x / x^2 : ℝ) : ℂ)) x
    rw [he]
    exact h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := q) (u' := q') (v := phase) (v' := p')
    (by simpa [uIcc_of_le hab] using hqc) phase_cont.continuousOn
    (by rw [min_eq_left hab, max_eq_right hab]
        exact fun x hx => hqd x ⟨hx.1.le, hx.2.le⟩)
    (fun x _ => phase_deriv x)
    ((by simpa [uIcc_of_le hab] using hq'c : ContinuousOn q' [[a, b]]).intervalIntegrable)
    (hp'c.intervalIntegrable _ _)
  have heq : (∫ x in a..b, phase x * (A x : ℂ)) =
      q b * phase b - q a * phase a - ∫ x in a..b, q' x * phase x := by
    rw [← hibp]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn x hx)
    dsimp [q, p']
    push_cast
    field_simp
    ring_nf
    simp [pow_two, Complex.I_mul_I]
  have hqbound x (hx : x ∈ Icc a b) : ‖q x * phase x‖ ≤ (1/2) * (M/x) := by
    simp only [q, norm_mul, norm_div, phase_norm, mul_one, Complex.norm_I,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (ha.trans_le hx.1)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hM x hx)
      (ha.trans_le hx.1).le) (by norm_num)
  have hInvC : ContinuousOn (fun x : ℝ => 1 / x^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun x hx => pow_ne_zero _ (hn x hx))
  have hInv : (∫ x in a..b, 1 / x^2) = 1/a - 1/b := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(1/x)) (f' := fun x : ℝ => 1/x^2)
      (a := a) (b := b) (fun x hx => by
        rw [uIcc_of_le hab] at hx
        have h := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) (hn x hx)).neg
        convert h using 1
        · rfl
        · simp [neg_div])
      ((by simpa [uIcc_of_le hab] using hInvC :
        ContinuousOn (fun x : ℝ => 1 / x^2) [[a, b]]).intervalIntegrable)
    rw [H]
    ring
  have hmajor x (hx : x ∈ Icc a b) :
      ‖q' x * phase x‖ ≤ (1/(2*a)) * |D x| + (M/2) * (1/x^2) := by
    have hx0 := ha.trans_le hx.1
    calc
      ‖q' x * phase x‖ = (1/2) * |D x / x - A x / x^2| := by
        simp only [q', norm_mul, norm_div, phase_norm, mul_one, Complex.norm_I,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (1/2) * (|D x / x| + |A x / x^2|) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [Real.norm_eq_abs] using norm_sub_le (D x / x) (A x / x^2)
      _ ≤ (1/2) * (|D x| / a + M / x^2) := by
        rw [abs_div, abs_div, abs_of_pos hx0, abs_of_pos (sq_pos_of_pos hx0)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) ha hx.1)
          (div_le_div_of_nonneg_right (hM x hx) (sq_nonneg _))
      _ = _ := by ring
  have hrem : ‖∫ x in a..b, q' x * phase x‖ ≤
      (1/(2*a)) * V + (M/2) * (1/a - 1/b) := by
    have hi₁ := (hD.abs.const_mul (1/(2*a))).intervalIntegrable (μ := volume) a b
    have hi₂ : IntervalIntegrable (fun x : ℝ => (M/2) * (1/x^2)) volume a b := by
      exact ((hInvC.const_mul (M/2)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    calc
      _ ≤ ∫ x in a..b, (1/(2*a)) * |D x| + (M/2) * (1/x^2) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hi₁.add hi₂)
        exact Eventually.of_forall fun x hx => hmajor x ⟨hx.1.le, hx.2⟩
      _ ≤ _ := by
        rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hInv]
        gcongr
  rw [heq]
  calc
    _ ≤ ‖q b * phase b‖ + ‖q a * phase a‖ + ‖∫ x in a..b, q' x * phase x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1/2) * (M/b) + (1/2) * (M/a) + ((1/(2*a)) * V + (M/2) * (1/a - 1/b)) :=
      add_le_add (add_le_add (hqbound b ⟨hab, le_rfl⟩) (hqbound a ⟨le_rfl, hab⟩)) hrem
    _ = _ := by ring

private lemma phase_even (x : ℝ) : phase (-x) = phase x := by
  simp [phase]

private lemma center_norm_le (a b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    ‖∫ x in -a..a, f x‖ ≤ ‖∫ x in -b..b, f x‖ +
      ‖∫ x in a..b, f x‖ + ‖∫ x in a..b, f (-x)‖ := by
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-b) (-a)) (hf.intervalIntegrable (-a) a)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-b) a) (hf.intervalIntegrable a b)
  have he : (∫ x in -a..a, f x) = (∫ x in -b..b, f x) -
      (∫ x in a..b, f x) - (∫ x in a..b, f (-x)) := by
    rw [intervalIntegral.integral_comp_neg, ← h₂, ← h₁]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

/-- The real part on the fixed central interval exceeds the bounds for both tails. -/
private lemma phase_integral_lower {R : ℝ} (hR : 5/4 ≤ R) :
    1/4 ≤ ‖∫ x in -R..R, phase x‖ := by
  let r : ℝ := 5/4
  have hr : -r ≤ r := by norm_num [r]
  have hre : (∫ x in -r..r, phase x).re = ∫ x in -r..r, Real.cos (x^2) := by
    rw [intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_of_le hr]
    have hi : IntegrableOn phase (Ioc (-r) r) volume := phase_cont.integrableOn_Ioc
    refine (integral_re (𝕜 := ℂ) hi).symm.trans ?_
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    change (phase x).re = _
    rw [phase, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re]
    simp
  have hc : (1/4 : ℝ) + 2/r ≤ (∫ x in -r..r, phase x).re := by
    rw [hre]
    calc
      _ ≤ ∫ x in -r..r, 1 - x^4/2 := by
        have h₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-r) r :=
          continuous_const.intervalIntegrable _ _
        have h₂ : IntervalIntegrable (fun x : ℝ => x^4/2) volume (-r) r :=
          ((continuous_id.pow 4).div_const 2).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const,
          intervalIntegral.integral_div, integral_pow]
        norm_num [r]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hr
          ((continuous_const.sub ((continuous_id.pow 4).div_const 2)).intervalIntegrable _ _)
          ((Real.continuous_cos.comp (continuous_id.pow 2)).intervalIntegrable _ _)
        intro x _
        change 1 - x^4/2 ≤ Real.cos (x^2)
        rw [show x^4 = (x^2)^2 by ring]
        exact Real.one_sub_sq_div_two_le_cos
  have htail : ‖∫ x in r..R, phase x‖ ≤ 1/r := by
    simpa using tail_bound (A := fun _ => 1) (D := fun _ => 0)
      (a := r) (b := R) (M := 1) (V := 0)
      (by norm_num [r]) hR continuous_const continuous_const
      (fun x _ => hasDerivAt_const x (1 : ℝ)) (by simp) (by simp)
  have hn := center_norm_le r R phase_cont
  simp only [phase_even] at hn
  have := Complex.re_le_norm (∫ x in -r..r, phase x)
  linarith

private lemma variation_nonneg {A D : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hD : Continuous D)
    (hd : ∀ x ∈ Icc a b, HasDerivAt A (D x) x)
    (hs : ∀ x ∈ Icc a b, 0 ≤ D x) :
    (∫ x in a..b, |D x|) = A b - A a := by
  calc
    _ = ∫ x in a..b, D x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact abs_of_nonneg (hs x hx)
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hd) (hD.intervalIntegrable _ _)

private lemma variation_nonpos {A D : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hD : Continuous D)
    (hd : ∀ x ∈ Icc a b, HasDerivAt A (D x) x)
    (hs : ∀ x ∈ Icc a b, D x ≤ 0) :
    (∫ x in a..b, |D x|) = A a - A b := by
  have H := variation_nonneg (A := fun x => -A x) (D := fun x => -D x)
    hab hD.neg (fun x hx => (hd x hx).neg) (fun x hx => neg_nonneg.mpr (hs x hx))
  simpa only [abs_neg, neg_sub_neg] using H

private def bessel (x : ℝ) : ℝ := (1 + x^2) ^ (-(1/8) : ℝ)

private def besselDeriv (x : ℝ) : ℝ :=
  (-(1/8)) * (1+x^2) ^ (-(1/8) - 1 : ℝ) * (2*x)

private lemma bessel_pos (x : ℝ) : 0 < bessel x :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma bessel_le_one (x : ℝ) : bessel x ≤ 1 := by
  unfold bessel
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · linarith [sq_nonneg x]
  · norm_num

private lemma bessel_deriv (x : ℝ) : HasDerivAt bessel (besselDeriv x) x := by
  have h := ((hasDerivAt_id x).pow 2).const_add (1 : ℝ)
  have h0 : (1 + (id ^ 2) x : ℝ) ≠ 0 := by change 1 + x^2 ≠ 0; positivity
  convert h.rpow_const (p := -(1/8 : ℝ)) (Or.inl h0) using 1
  · rfl
  · simp [besselDeriv]
    ring

private lemma bessel_cont : Continuous bessel :=
  continuous_iff_continuousAt.mpr fun x => (bessel_deriv x).continuousAt

private lemma besselDeriv_cont : Continuous besselDeriv := by
  have hc : Continuous (fun x : ℝ => (1 + x^2) ^ (-(1/8) - 1 : ℝ)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro x
    exact Or.inl (by positivity)
  exact (hc.const_mul (-(1/8))).mul (by fun_prop)

private lemma besselDeriv_nonpos {x : ℝ} (hx : 0 ≤ x) : besselDeriv x ≤ 0 := by
  unfold besselDeriv
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity)

private lemma besselDeriv_nonneg {x : ℝ} (hx : x ≤ 0) : 0 ≤ besselDeriv x := by
  unfold besselDeriv
  exact mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx)

private lemma bessel_variation {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, |besselDeriv x|) ≤ 2 := by
  by_cases ha : 0 ≤ a
  · rw [variation_nonpos hab besselDeriv_cont (fun x _ => bessel_deriv x)
      (fun _ hx => besselDeriv_nonpos (ha.trans hx.1))]
    linarith [bessel_le_one a, bessel_pos b]
  by_cases hb : b ≤ 0
  · rw [variation_nonneg hab besselDeriv_cont (fun x _ => bessel_deriv x)
      (fun _ hx => besselDeriv_nonneg (hx.2.trans hb))]
    linarith [bessel_le_one b, bessel_pos a]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (besselDeriv_cont.abs.intervalIntegrable (μ := volume) a 0)
    (besselDeriv_cont.abs.intervalIntegrable (μ := volume) 0 b),
    variation_nonneg (le_of_not_ge ha) besselDeriv_cont (fun x _ => bessel_deriv x)
      (fun _ hx => besselDeriv_nonneg hx.2),
    variation_nonpos (le_of_not_ge hb) besselDeriv_cont (fun x _ => bessel_deriv x)
      (fun _ hx => besselDeriv_nonpos hx.1)]
  linarith [bessel_le_one 0, bessel_pos a, bessel_pos b]

private def radius (t : ℝ) : ℝ := 2*π*t^2

private def coord (t k x : ℝ) : ℝ := π*t^2 + k*x

private def window (t : ℝ) : ℝ := π*t/2

private def extent (t : ℝ) : ℝ := 5*π*t

private def raw (η : ℝ → ℝ) (t k x : ℝ) : ℝ :=
  η (coord t k x / radius t) * bessel (coord t k x)

private def amplitude (η : ℝ → ℝ) (t k x : ℝ) : ℝ := √t * raw η t k x

private def scaledBessel (t k x : ℝ) : ℝ := √t * bessel (coord t k x)

private lemma radius_pos {t : ℝ} (ht : 0 < t) : 0 < radius t := by
  unfold radius
  positivity

private lemma raw_cont {η : ℝ → ℝ} (hη : Continuous η) (t k : ℝ) :
    Continuous (raw η t k) := by
  have hc : Continuous (coord t k) := by unfold coord; fun_prop
  exact (hη.comp (hc.div_const _)).mul (bessel_cont.comp hc)

private lemma amplitude_cont {η : ℝ → ℝ} (hη : Continuous η) (t k : ℝ) :
    Continuous (amplitude η t k) :=
  (raw_cont hη t k).const_mul _

private lemma coord_upper {t k : ℝ} (ht : 0 < t) (hk : |k| = t) (x : ℝ) :
    |coord t k x| ≤ π*t^2 + t*|x| := by
  unfold coord
  calc
    _ ≤ |π*t^2| + |k*x| := abs_add_le _ _
    _ = _ := by rw [abs_of_nonneg (by positivity : 0 ≤ π*t^2), abs_mul, hk]

private lemma cutoff_eq_one {η : ℝ → ℝ} (hη : ∀ x, |x| ≤ 1 → η x = 1)
    {t k x : ℝ} (ht : 0 < t) (hk : |k| = t) (hx : |x| ≤ window t) :
    η (coord t k x / radius t) = 1 := by
  apply hη
  rw [abs_div, abs_of_pos (radius_pos ht), div_le_iff₀ (radius_pos ht), one_mul]
  have h := coord_upper ht hk x
  have hm := mul_le_mul_of_nonneg_left hx ht.le
  unfold window at hm
  unfold radius
  nlinarith [mul_nonneg pi_pos.le (sq_nonneg t)]

private lemma cutoff_arg_mem {t k x : ℝ} (ht : 0 < t) (hk : |k| = t)
    (hx : |x| ≤ extent t) :
    coord t k x / radius t ∈ Icc (-3 : ℝ) 3 := by
  apply abs_le.mp
  rw [abs_div, abs_of_pos (radius_pos ht), div_le_iff₀ (radius_pos ht)]
  have h := coord_upper ht hk x
  have hm := mul_le_mul_of_nonneg_left hx ht.le
  unfold extent at hm
  unfold radius
  nlinarith

private lemma scaledBessel_eq {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    scaledBessel t k x = (1/t^4 + (π + k*x/t^2)^2) ^ (-(1/8) : ℝ) := by
  have he : 1 + coord t k x ^ 2 = t^4 * (1/t^4 + (π + k*x/t^2)^2) := by
    unfold coord
    field_simp [ht.ne']
  have hp : (t^4) ^ (-(1/8) : ℝ) = (√t)⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le, Real.sqrt_eq_rpow]
    norm_num
    exact Real.rpow_neg ht.le _
  rw [scaledBessel, bessel, he, Real.mul_rpow (by positivity) (by positivity), hp,
    ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_mul]

private lemma near_coord {t k x : ℝ} (ht : 0 < t) (hk : |k| = t)
    (hx : |x| ≤ window t) :
    π*t^2/2 ≤ coord t k x := by
  have hm := mul_le_mul_of_nonneg_left hx ht.le
  have he : |k*x| = t*|x| := by rw [abs_mul, hk]
  unfold window at hm
  unfold coord
  linarith [neg_abs_le (k*x)]

private lemma near_bessel_bound {t k x : ℝ} (ht : 0 < t) (hk : |k| = t)
    (hx : |x| ≤ window t) :
    |scaledBessel t k x| ≤ 1 := by
  rw [scaledBessel_eq ht, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
  have hc := near_coord ht hk hx
  have hb : -(π/2) ≤ k*x/t^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    unfold coord at hc
    linarith
  have hbase : 1 ≤ π + k*x/t^2 := by linarith [pi_gt_three]
  have hsq : 1 ^ 2 ≤ (π + k*x/t^2)^2 :=
    pow_le_pow_left₀ (by norm_num) hbase 2
  linarith [show 0 ≤ 1/t^4 by positivity]

private lemma coord_deriv (t k x : ℝ) : HasDerivAt (coord t k) k x := by
  have h := ((hasDerivAt_id x).const_mul k).const_add (π*t^2)
  rw [mul_one] at h
  exact h

private lemma scaledBessel_deriv (t k x : ℝ) :
    HasDerivAt (scaledBessel t k) (√t * (besselDeriv (coord t k x) * k)) x := by
  exact ((bessel_deriv (coord t k x)).comp x (coord_deriv t k x)).const_mul √t

/-- Within the inner window the cutoff is one and the normalized amplitude is monotone. -/
private lemma near_tail {η : ℝ → ℝ} (hη : ∀ x, |x| ≤ 1 → η x = 1)
    {t k R : ℝ} (ht : 0 < t) (hk : |k| = t) (hR : 0 < R) (hRw : R ≤ window t) :
    ‖∫ x in R..window t, phase x * (amplitude η t k x : ℂ)‖ ≤ 1/R + 1/(2*R) := by
  have habs x (hx : x ∈ Icc R (window t)) : |x| ≤ window t := by
    rw [abs_of_pos (hR.trans_le hx.1)]
    exact hx.2
  have heq : (∫ x in R..window t, phase x * (amplitude η t k x : ℂ)) =
      ∫ x in R..window t, phase x * (scaledBessel t k x : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hRw] at hx
    simp [amplitude, raw, scaledBessel, cutoff_eq_one hη ht hk (habs x hx)]
  rw [heq]
  let D x := √t * (besselDeriv (coord t k x) * k)
  have hc : Continuous (coord t k) := by unfold coord; fun_prop
  have hD : Continuous D := ((besselDeriv_cont.comp hc).mul_const k).const_mul _
  have hpos x : 0 ≤ scaledBessel t k x := mul_nonneg (Real.sqrt_nonneg _) (bessel_pos _).le
  have hbound x (hx : x ∈ Icc R (window t)) : |scaledBessel t k x| ≤ 1 :=
    near_bessel_bound ht hk (habs x hx)
  have hv : (∫ x in R..window t, |D x|) ≤ 1 := by
    have hu : ∀ x ∈ Icc R (window t), besselDeriv (coord t k x) ≤ 0 := by
      intro x hx
      exact besselDeriv_nonpos ((by positivity : 0 ≤ π*t^2/2).trans
        (near_coord ht hk (habs x hx)))
    by_cases h : 0 ≤ k
    · rw [variation_nonpos hRw hD (fun x _ => scaledBessel_deriv t k x) (fun x hx =>
        mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (mul_nonpos_of_nonpos_of_nonneg (hu x hx) h))]
      have hR' := hbound R ⟨le_rfl, hRw⟩
      linarith [le_abs_self (scaledBessel t k R), hpos (window t)]
    · rw [variation_nonneg hRw hD (fun x _ => scaledBessel_deriv t k x) (fun x hx =>
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg_of_nonpos_of_nonpos (hu x hx) (le_of_not_ge h)))]
      have hw := hbound (window t) ⟨hRw, le_rfl⟩
      linarith [le_abs_self (scaledBessel t k (window t)), hpos R]
  exact tail_bound hR hRw
    ((bessel_cont.comp hc).const_mul _) hD (fun x _ => scaledBessel_deriv t k x) hbound hv

private lemma affine_bessel_variation {a b t k : ℝ} (hab : a ≤ b) (hk : k ≠ 0) :
    (∫ x in a..b, |besselDeriv (coord t k x) * k|) ≤ 2 := by
  simp_rw [abs_mul, intervalIntegral.integral_mul_const]
  have hnonneg : 0 ≤ ∫ x in a..b, |besselDeriv (coord t k x)| :=
    intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg _
  rw [← abs_of_nonneg hnonneg]
  change |(∫ x in a..b, |besselDeriv (π*t^2 + k*x)|)| * |k| ≤ 2
  simp_rw [add_comm (π*t^2)]
  rw [intervalIntegral.integral_comp_mul_add (fun x => |besselDeriv x|) hk (π*t^2)]
  simp only [smul_eq_mul, abs_mul, abs_inv, mul_comm (|k|⁻¹), mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hk), mul_one]
  rw [intervalIntegral.abs_intervalIntegral_eq, uIoc,
    ← intervalIntegral.integral_of_le min_le_max,
    abs_of_nonneg (intervalIntegral.integral_nonneg min_le_max fun x _ => abs_nonneg _)]
  exact bessel_variation min_le_max

private lemma scaled_integral (c : ℝ) (A : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, phase x * ((c * A x : ℝ) : ℂ)) =
      (c : ℂ) * ∫ x in a..b, phase x * (A x : ℂ) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  push_cast
  ring

/-- The unscaled amplitude has uniformly bounded variation on the outer intervals. -/
private lemma outer_tail {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {M t k : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x ∈ Icc (-3 : ℝ) 3, |deriv η x| ≤ M)
    (ht : 0 < t) (hk : |k| = t) :
    ‖∫ x in window t..extent t, phase x * (amplitude η t k x : ℂ)‖ ≤
      ((4 + 5*M/2)/π) * (√t)⁻¹ := by
  have hw : 0 < window t := by unfold window; positivity
  have hwe : window t ≤ extent t := by
    unfold window extent
    linarith [mul_nonneg pi_pos.le ht.le]
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, abs_zero] at hk
    exact ht.ne' hk.symm
  have htr := div_nonneg ht.le (radius_pos ht).le
  let c x := coord t k x / radius t
  let D x := deriv η (c x) * (k/radius t) * bessel (coord t k x) +
    η (c x) * (besselDeriv (coord t k x) * k)
  have hc : Continuous (coord t k) := by unfold coord; fun_prop
  have hcc : Continuous c := hc.div_const _
  have hηD : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hD : Continuous D :=
    (((hηD.comp hcc).mul_const _).mul (bessel_cont.comp hc)).add
      ((hη.continuous.comp hcc).mul ((besselDeriv_cont.comp hc).mul_const k))
  have hd x : HasDerivAt (raw η t k) (D x) x := by
    have H := (hη.differentiable (by simp) (c x)).hasDerivAt
    exact (H.comp x ((coord_deriv t k x).div_const (radius t))).mul
      ((bessel_deriv (coord t k x)).comp x (coord_deriv t k x))
  have hraw x : |raw η t k x| ≤ 1 := by
    rw [raw, abs_mul, abs_of_nonneg (hη01 _).1, abs_of_pos (bessel_pos _)]
    exact mul_le_one₀ (hη01 _).2 (bessel_pos _).le (bessel_le_one _)
  have habs x (hx : x ∈ Icc (window t) (extent t)) : |x| ≤ extent t := by
    rw [abs_of_pos (hw.trans_le hx.1)]
    exact hx.2
  have hmajor x (hx : x ∈ Icc (window t) (extent t)) :
      |D x| ≤ M * (t/radius t) + |besselDeriv (coord t k x) * k| := by
    have hcut : |deriv η (c x)| ≤ M := hM _ (cutoff_arg_mem ht hk (habs x hx))
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_div, hk, abs_of_pos (radius_pos ht),
        abs_of_pos (bessel_pos _)]
      calc
        _ ≤ |deriv η (c x)| * (t/radius t) * 1 :=
          mul_le_mul_of_nonneg_left (bessel_le_one _) (mul_nonneg (abs_nonneg _) htr)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right hcut htr
    · rw [abs_mul, abs_of_nonneg (hη01 _).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hη01 _).2
  have hV : (∫ x in window t..extent t, |D x|) ≤ 5*M/2 + 2 := by
    have h₁ : IntervalIntegrable (fun _ : ℝ => M * (t/radius t)) volume (window t) (extent t) :=
      continuous_const.intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun x => |besselDeriv (coord t k x) * k|)
        volume (window t) (extent t) :=
      (((besselDeriv_cont.comp hc).mul_const k).abs).intervalIntegrable _ _
    calc
      _ ≤ ∫ x in window t..extent t, M * (t/radius t) + |besselDeriv (coord t k x) * k| :=
        intervalIntegral.integral_mono_on hwe (hD.abs.intervalIntegrable _ _) (h₁.add h₂) hmajor
      _ ≤ _ := by
        rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const, smul_eq_mul]
        apply add_le_add _ (affine_bessel_variation hwe hk0)
        calc
          _ ≤ extent t * (M * (t/radius t)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM0 htr)
          _ = _ := by
            unfold extent radius
            field_simp [ht.ne', pi_ne_zero]
  have htail := tail_bound hw hwe (raw_cont hη.continuous t k) hD
    (fun x _ => hd x) (fun x _ => hraw x) hV
  change ‖∫ x in window t..extent t, phase x * ((√t * raw η t k x : ℝ) : ℂ)‖ ≤ _
  rw [scaled_integral, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)).trans_eq ?_
  have hsq := Real.sq_sqrt ht.le
  have hs : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  unfold window
  field_simp [ht.ne', pi_ne_zero, hs]
  nlinarith [congrArg (fun z : ℝ => z * (4 + 5*M/2)) hsq]

private def limitingAmplitude : ℝ := (π^2) ^ (-(1/8) : ℝ)

private lemma limitingAmplitude_pos : 0 < limitingAmplitude := by
  unfold limitingAmplitude
  positivity

private lemma scaledBessel_limit (x : ℝ) :
    Tendsto (fun t => scaledBessel t t x) atTop (𝓝 limitingAmplitude) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv4 : Tendsto (fun t : ℝ => 1/t^4) atTop (𝓝 0) := by
    simpa [inv_pow, one_div] using hinv.pow 4
  have hdiv : Tendsto (fun t : ℝ => x/t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul x
  have hlin : Tendsto (fun t : ℝ => π + x/t) atTop (𝓝 π) := by
    simpa using hdiv.const_add π
  have hbase : Tendsto (fun t : ℝ => 1/t^4 + (π + x/t)^2) atTop (𝓝 (π^2)) := by
    simpa using hinv4.add (hlin.pow 2)
  refine (hbase.rpow_const (p := -(1/8 : ℝ)) (Or.inl (by positivity))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he : t*x/t^2 = x/t := by field_simp [ht.ne']
  rw [scaledBessel_eq ht, he]

private lemma eventually_window (R : ℝ) : ∀ᶠ t : ℝ in atTop, R ≤ window t := by
  filter_upwards [eventually_ge_atTop (2*R/π)] with t ht
  unfold window
  linarith [(div_le_iff₀ pi_pos).mp ht]

private lemma core_limit {η : ℝ → ℝ} (hηc : Continuous η)
    (hη : ∀ x, |x| ≤ 1 → η x = 1) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun t => ∫ x in -R..R, phase x * (amplitude η t t x : ℂ)) atTop
      (𝓝 ((∫ x in -R..R, phase x) * (limitingAmplitude : ℂ))) := by
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun t =>
      (phase_cont.mul (Complex.continuous_ofReal.comp
        (amplitude_cont hηc t t))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_window R] with t ht htw
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by linarith : -R ≤ R)] at hx
    have hwin : |x| ≤ window t := (abs_le.mpr ⟨hx.1.le, hx.2⟩).trans htw
    have hk : |t| = t := abs_of_pos ht
    have he : amplitude η t t x = scaledBessel t t x := by
      simp [amplitude, raw, scaledBessel, cutoff_eq_one hη ht hk hwin]
    rw [he, norm_mul, phase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact near_bessel_bound ht hk hwin
  · exact continuous_const.intervalIntegrable _ _
  · refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le (by linarith : -R ≤ R)] at hx
    refine ((scaledBessel_limit x).ofReal.const_mul (phase x)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_window R] with t ht htw
    have hwin : |x| ≤ window t := (abs_le.mpr ⟨hx.1.le, hx.2⟩).trans htw
    simp [amplitude, raw, scaledBessel, cutoff_eq_one hη ht (abs_of_pos ht) hwin]

private lemma amplitude_reflect (η : ℝ → ℝ) (t k x : ℝ) :
    amplitude η t k (-x) = amplitude η t (-k) x := by
  simp [amplitude, raw, coord, mul_neg, neg_mul]

private lemma scaled_split {η : ℝ → ℝ} (hη : Continuous η) (t a b : ℝ) :
    ‖∫ x in -a..a, phase x * (amplitude η t t x : ℂ)‖ ≤
      ‖∫ x in -b..b, phase x * (amplitude η t t x : ℂ)‖ +
      ‖∫ x in a..b, phase x * (amplitude η t t x : ℂ)‖ +
      ‖∫ x in a..b, phase x * (amplitude η t (-t) x : ℂ)‖ := by
  simpa only [Pi.mul_apply, Function.comp_apply, phase_even, amplitude_reflect] using
    center_norm_le a b (phase_cont.mul (Complex.continuous_ofReal.comp
      (amplitude_cont hη t t)))

/-- The normalized integrals have a positive lower bound for all sufficiently large scales. -/
private lemma scaled_lower {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (hη1 : ∀ x, |x| ≤ 1 → η x = 1) :
    ∀ᶠ t : ℝ in atTop, limitingAmplitude/16 <
      ‖∫ x in -(extent t)..extent t, phase x * (amplitude η t t x : ℂ)‖ := by
  let c := limitingAmplitude
  have hc : 0 < c := limitingAmplitude_pos
  obtain ⟨R, hR⟩ := exists_gt (max (5/4 : ℝ) (96/c))
  have hR₀ : 5/4 ≤ R := (le_max_left _ _).trans hR.le
  have hRpos : 0 < R := by linarith
  have hnear : 3/R < c/32 := by
    have h := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hR)
    apply (div_lt_iff₀ hRpos).mpr
    linarith
  let J := ∫ x in -R..R, phase x
  have hJ : 1/4 ≤ ‖J‖ := phase_integral_lower hR₀
  have hnorm : c/8 < ‖J * (c : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    nlinarith [mul_le_mul_of_nonneg_right hJ hc.le]
  have hcore := (core_limit hη.continuous hη1 hRpos.le).norm.eventually (lt_mem_nhds hnorm)
  have hηD : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hcompact : IsCompact (Icc (-3 : ℝ) 3) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hηD.abs.continuousOn
  have hM' x (hx : x ∈ Icc (-3 : ℝ) 3) : |deriv η x| ≤ M := hM ⟨x, hx, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0 (by norm_num))
  let K := (4 + 5*M/2)/π
  have hdecay : Tendsto (fun t : ℝ => K * (√t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul K
  have hfar := hdecay.eventually (gt_mem_nhds (show (0 : ℝ) < c/64 from div_pos hc (by norm_num)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_window R, hcore, hfar] with t ht htw htcore htfar
  have hk : |t| = t := abs_of_pos ht
  have hk' : |-t| = t := by rw [abs_neg, hk]
  have hn₁ := near_tail hη1 ht hk hRpos htw
  have hn₂ := near_tail hη1 ht hk' hRpos htw
  have hf₁ := outer_tail hη hη01 hM0 hM' ht hk
  have hf₂ := outer_tail hη hη01 hM0 hM' ht hk'
  have h₁ := scaled_split hη.continuous t R (window t)
  have h₂ := scaled_split hη.continuous t (window t) (extent t)
  change c/8 < ‖∫ x in -R..R, phase x * (amplitude η t t x : ℂ)‖ at htcore
  change K * (√t)⁻¹ < c/64 at htfar
  change c/16 < _
  change ‖∫ x in window t..extent t, phase x * (amplitude η t t x : ℂ)‖ ≤ K * (√t)⁻¹ at hf₁
  change ‖∫ x in window t..extent t, phase x * (amplitude η t (-t) x : ℂ)‖ ≤ K * (√t)⁻¹ at hf₂
  have hns : 2 * (1/R + 1/(2*R)) = 3/R := by ring
  linarith

private def integrand (η : ℝ → ℝ) (t ξ : ℝ) : ℂ :=
  Complex.exp (((2*π*ξ - (1/t^2)*ξ^2 : ℝ) : ℂ) * Complex.I) *
    (η (ξ/radius t) : ℂ) / (((1+ξ^2)^(1/8 : ℝ) : ℝ) : ℂ)

/-- Complete the square and substitute `ξ = πt² + tx`. -/
private lemma change_variables {η : ℝ → ℝ}
    (hη0 : ∀ x, 2 ≤ |x| → η x = 0) {t : ℝ} (ht : 0 < t) :
    ‖∫ ξ : ℝ, integrand η t ξ‖ =
      √t * ‖∫ x in -(extent t)..extent t, phase x * (amplitude η t t x : ℂ)‖ := by
  let a := t * -(extent t) + π*t^2
  let b := t * extent t + π*t^2
  have ha : a = -(2 * radius t) := by
    unfold a extent radius
    ring
  have hb : 2 * radius t ≤ b := by
    unfold b extent radius
    nlinarith [mul_nonneg pi_pos.le (sq_nonneg t)]
  have hab : a ≤ b := by
    linarith [radius_pos ht]
  have hsupp (ξ : ℝ) (hξ : ξ ∉ Ioc a b) : integrand η t ξ = 0 := by
    have H : ξ ≤ a ∨ b < ξ := by
      simpa only [mem_Ioc, not_and_or, not_lt, not_le] using hξ
    have habs : 2 * radius t ≤ |ξ| := by
      rcases H with h | h
      · linarith [neg_abs_le ξ]
      · linarith [le_abs_self ξ]
    have hcut : 2 ≤ |ξ / radius t| := by
      rw [abs_div, abs_of_pos (radius_pos ht), le_div_iff₀ (radius_pos ht)]
      exact habs
    simp [integrand, hη0 _ hcut]
  have hsub :
      (∫ ξ : ℝ, integrand η t ξ) =
        t • ∫ x in -(extent t)..extent t, integrand η t (t*x + π*t^2) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      ← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.smul_integral_comp_mul_add
      (integrand η t) (a := -(extent t)) (b := extent t) t (π*t^2)).symm
  let rot := Complex.exp ((((π*t)^2 : ℝ) : ℂ) * Complex.I)
  have hrot : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hpoint (x : ℝ) :
      integrand η t (t*x + π*t^2) = rot * (phase x * (raw η t t x : ℂ)) := by
    have hphase : 2*π*(t*x + π*t^2) - (1/t^2)*(t*x + π*t^2)^2 =
        (π*t)^2 - x^2 := by
      field_simp [ht.ne']
      ring
    have hcoord : t*x + π*t^2 = coord t t x := add_comm _ _
    have hexp : Complex.exp ((((π*t)^2 - x^2 : ℝ) : ℂ) * Complex.I) = rot * phase x := by
      rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add]
      congr 1
      rw [phase, Complex.ofReal_pow, neg_mul]
    rw [integrand, hphase, hexp, hcoord, raw, bessel, Real.rpow_neg (by positivity)]
    push_cast
    ring
  rw [hsub]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, norm_smul, norm_mul, hrot, one_mul,
    Real.norm_eq_abs, abs_of_pos ht]
  change t * ‖∫ x in -(extent t)..extent t, phase x * (raw η t t x : ℂ)‖ =
    √t * ‖∫ x in -(extent t)..extent t, phase x * ((√t * raw η t t x : ℝ) : ℂ)‖
  rw [scaled_integral, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, ← pow_two, Real.sq_sqrt ht.le]

end OMA.Mo419683

open OMA.Mo419683 in
theorem OMA.solution : type_of% @OMA.S_mo_419683.main := by
  intro η hη hη01 hη1 hη0 N₀ C
  have hgrowth : Tendsto (fun t : ℝ => (limitingAmplitude/16) * √t) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (by linarith [limitingAmplitude_pos])
  have hg := tendsto_atTop.1 hgrowth (C+1)
  have hev : ∀ᶠ t : ℝ in atTop, max 1 N₀ ≤ t ∧
      C+1 ≤ (limitingAmplitude/16) * √t ∧
      limitingAmplitude/16 <
        ‖∫ x in -(extent t)..extent t, phase x * (amplitude η t t x : ℂ)‖ := by
    exact (eventually_ge_atTop (max 1 N₀)).and (hg.and (scaled_lower hη hη01 hη1))
  obtain ⟨t, htN, htC, htJ⟩ := hev.exists
  have ht1 : 1 ≤ t := (le_max_left _ _).trans htN
  have ht : 0 < t := by linarith
  have hsq : t ≤ t^2 := by nlinarith [sq_nonneg (t-1)]
  refine ⟨radius t, 1/t^2, ?_, ?_, ?_⟩
  · calc
      max 1 N₀ ≤ t := htN
      _ ≤ t^2 := hsq
      _ ≤ radius t := by
        unfold radius
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ 2*π by linarith [pi_gt_three]) (sq_nonneg t)
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (sq_pos_of_pos ht), one_mul]
    exact ht1.trans hsq
  · change C < ‖∫ ξ : ℝ, integrand η t ξ‖
    rw [change_variables hη0 ht]
    have H := mul_lt_mul_of_pos_left htJ (Real.sqrt_pos.mpr ht)
    linarith
