import OMAStatements.S_mo_54206

open OMA.S_mo_54206
open Set Filter MeasureTheory

namespace OMA.BesselOrder

noncomputable section

private def gammaCoeff (a : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) * Real.Gamma (a + (n : ℝ) + 1))⁻¹

private def series (a z : ℝ) : ℝ := ∑' n : ℕ, gammaCoeff a n * z ^ n

private lemma gamma_ge {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.Gamma (a + 1) ≤ Real.Gamma (a + (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 ≤ a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 < a + (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one h
    rw [Nat.cast_succ, show a + ((n : ℝ) + 1) + 1 = (a + n + 1) + 1 by ring,
      Real.Gamma_add_one hp.ne']
    exact ih.trans (le_mul_of_one_le_left (Real.Gamma_pos_of_pos hp).le h)

private lemma coeff_pos {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 < gammaCoeff a n := by
  unfold gammaCoeff
  have := Real.Gamma_pos_of_pos (show 0 < a + (n : ℝ) + 1 by positivity)
  positivity

private lemma series_summable {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    Summable (fun n : ℕ => gammaCoeff a n * z ^ n) := by
  refine ((Real.summable_pow_div_factorial |z|).mul_left
    (Real.Gamma (a + 1))⁻¹).of_norm_bounded ?_
  intro n
  have hg := Real.Gamma_pos_of_pos (show 0 < a + 1 by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos ha n), abs_pow]
  calc
    gammaCoeff a n * |z| ^ n ≤
        ((n.factorial : ℝ) * Real.Gamma (a + 1))⁻¹ * |z| ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply inv_anti₀ (by positivity)
      exact mul_le_mul_of_nonneg_left (gamma_ge ha n) (by positivity)
    _ = _ := by rw [mul_inv_rev, div_eq_mul_inv]; ring

private lemma series_pos {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 < series a z := by
  unfold series
  apply (series_summable ha z).tsum_pos (i := 0)
  · intro n
    exact mul_nonneg (coeff_pos ha n).le (pow_nonneg hz _)
  · simpa using coeff_pos ha 0

private lemma coeff_shift (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * gammaCoeff a (n + 1) = gammaCoeff (a + 1) n := by
  simp only [gammaCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [show a + ((n : ℝ) + 1) + 1 = a + 1 + n + 1 by ring]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_assoc, mul_inv_rev]
  calc
    _ = ((↑n + 1) * (↑n + 1)⁻¹) *
      ((↑n.factorial : ℝ) * Real.Gamma (a + 1 + ↑n + 1))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

set_option maxHeartbeats 1000000 in
/-- Termwise differentiation shifts the order of the reciprocal-gamma series by one.
adapted from `derivative` in oeis-a111495.lean. -/
private lemma series_deriv {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    HasDerivAt (series a) (series (a + 1) z) z := by
  let R := |z| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let d (n : ℕ) (y : ℝ) := match n with
    | 0 => 0
    | k + 1 => gammaCoeff (a + 1) k * y ^ k
  have hd (n : ℕ) (y : ℝ) :
      HasDerivAt (fun v => gammaCoeff a n * v ^ n) (d n y) y := by
    cases n with
    | zero => simpa [d] using hasDerivAt_const y (gammaCoeff a 0)
    | succ n =>
      apply ((hasDerivAt_pow (n + 1) y).const_mul (gammaCoeff a (n + 1))).congr_deriv
      change gammaCoeff a (n + 1) * ((↑(n + 1) : ℝ) * y ^ (n + 1 - 1)) =
        gammaCoeff (a + 1) n * y ^ n
      rw [Nat.cast_succ, Nat.add_sub_cancel, ← coeff_shift a n]
      ring
  have ha' : 0 ≤ a + 1 := by linarith
  have hs : Summable (fun n => d n R) :=
    (summable_nat_add_iff 1).mp (series_summable ha' R)
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-R) R) : ‖d n y‖ ≤ d n R := by
    cases n with
    | zero => simp [d]
    | succ n =>
      simp only [d, Real.norm_eq_abs, abs_mul, abs_of_pos (coeff_pos ha' n), abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (coeff_pos ha' n).le
  have hz : z ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have h := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hd n y) hb (y₀ := z) hz (series_summable ha z) hz
  have hsz : Summable (fun n => d (n + 1) z) := series_summable ha' z
  have he : (∑' n, d n z) = series (a + 1) z :=
    (tsum_eq_zero_add' hsz).trans (zero_add _)
  exact h.congr_deriv he

private lemma first_kind {a x : ℝ} (hx : 0 < x) :
    besselI a x = (x / 2) ^ a * series a ((x / 2) ^ 2) := by
  unfold besselI series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Real.rpow_add (by positivity), ← show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by push_cast; rfl,
    Real.rpow_natCast, pow_mul, gammaCoeff, div_eq_mul_inv]
  ring

private lemma coeff_order {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    gammaCoeff a n = (a + (n : ℝ) + 1) * gammaCoeff (a + 1) n := by
  have h : 0 < a + (n : ℝ) + 1 := by positivity
  simp only [gammaCoeff]
  rw [show a + 1 + (n : ℝ) + 1 = (a + (n : ℝ) + 1) + 1 by ring,
    Real.Gamma_add_one h.ne']
  rw [mul_left_comm, mul_inv_rev]
  calc
    _ = _ := by field_simp [h.ne', (Real.Gamma_pos_of_pos h).ne']

/-- The contiguous series relation follows from the gamma and factorial recurrences. -/
private lemma series_order {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    series a z - (a + 1) * series (a + 1) z = z * series (a + 1 + 1) z := by
  have hs := series_summable ha z
  have ht := (series_summable (show 0 ≤ a + 1 by linarith) z).mul_left (a + 1)
  unfold series
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
  have h0 : gammaCoeff a 0 * z ^ 0 - (a + 1) * (gammaCoeff (a + 1) 0 * z ^ 0) = 0 := by
    simp [coeff_order ha 0]
  rw [h0, zero_add]
  apply tsum_congr
  intro n
  simp only [pow_succ]
  have h₁ := coeff_order ha (n + 1)
  have h₂ := coeff_shift (a + 1) n
  rw [Nat.cast_succ] at h₁
  linear_combination (z ^ n * z) * (h₁ + h₂)

private def firstExt (a x : ℝ) : ℝ := (x / 2) ^ a * series a ((x / 2) ^ 2)

private lemma firstExt_continuous {a : ℝ} (ha : 0 ≤ a) : Continuous (firstExt a) := by
  have hs : Continuous (series a) := continuous_iff_continuousAt.mpr
    (fun z => (series_deriv ha z).continuousAt)
  unfold firstExt
  exact ((Real.continuous_rpow_const ha).comp (continuous_id.div_const 2)).mul
    (hs.comp ((continuous_id.div_const 2).pow 2))

private lemma firstExt_pos {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    0 < firstExt a x :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (series_pos ha (sq_nonneg _))

private lemma firstExt_deriv {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (firstExt a) (a / x * firstExt a x + firstExt (a + 1) x) x := by
  have hx₂ : 0 < x / 2 := by positivity
  have hd := (hasDerivAt_id x).div_const 2
  have hp := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx₂.ne')).comp x hd
  have hs := (series_deriv ha ((x / 2) ^ 2)).comp x (hd.pow 2)
  apply (hp.mul hs).congr_deriv
  simp only [id_eq, firstExt, Function.comp_apply, Nat.cast_ofNat, Pi.pow_apply]
  rw [Real.rpow_sub_one hx₂.ne', Real.rpow_add hx₂, Real.rpow_one]
  field_simp
  ring

private lemma firstExt_order {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    x * firstExt a x = 2 * (a + 1) * firstExt (a + 1) x + x * firstExt (a + 1 + 1) x := by
  have hx₂ : 0 < x / 2 := by positivity
  unfold firstExt
  rw [Real.rpow_add hx₂ (a + 1) 1, Real.rpow_add hx₂ a 1, Real.rpow_one]
  have h := series_order ha ((x / 2) ^ 2)
  linear_combination x * (x / 2) ^ a * h

private def scaledSlope (a x : ℝ) : ℝ := a * firstExt a x + x * firstExt (a + 1) x

private lemma scaledSlope_eq {a x : ℝ} (hx : 0 < x) :
    scaledSlope a x = x * (a / x * firstExt a x + firstExt (a + 1) x) := by
  unfold scaledSlope
  field_simp

private lemma scaledSlope_deriv {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    HasDerivAt (scaledSlope a) ((x + a ^ 2 / x) * firstExt a x) x := by
  have h := ((firstExt_deriv ha hx).const_mul a).add
    ((hasDerivAt_id x).mul (firstExt_deriv (show 0 ≤ a + 1 by linarith) hx))
  apply h.congr_deriv
  simp only [id_eq]
  have hrec := firstExt_order ha hx
  field_simp
  linear_combination -x * hrec

/-- The Wronskian multiplied by the argument has positive derivative on the positive axis. -/
private lemma first_mono {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : 0 < x) :
    deriv (besselI a) x / besselI a x < deriv (besselI b) x / besselI b x := by
  have hb : 0 < b := ha.trans_lt hab
  let W (y : ℝ) := firstExt a y * scaledSlope b y - firstExt b y * scaledSlope a y
  have hcont (c : ℝ) (hc : 0 ≤ c) : Continuous (scaledSlope c) :=
    (continuous_const.mul (firstExt_continuous hc)).add
      (continuous_id.mul (firstExt_continuous (by linarith)))
  have hW : Continuous W :=
    ((firstExt_continuous ha).mul (hcont b hb.le)).sub
      ((firstExt_continuous hb.le).mul (hcont a ha))
  have hW' (y : ℝ) (hy : 0 < y) :
      HasDerivAt W ((b ^ 2 - a ^ 2) / y * firstExt a y * firstExt b y) y := by
    apply (((firstExt_deriv ha hy).mul (scaledSlope_deriv hb.le hy)).sub
      ((firstExt_deriv hb.le hy).mul (scaledSlope_deriv ha hy))).congr_deriv
    rw [scaledSlope_eq hy (a := a), scaledSlope_eq hy (a := b)]
    ring
  have hmono : StrictMonoOn W (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hW.continuousOn
    rw [interior_Ici]
    intro y hy
    rw [(hW' y hy).deriv]
    have hsq : 0 < b ^ 2 - a ^ 2 := by
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]
      exact mul_pos (sub_pos.mpr hab) (by positivity)
    exact mul_pos (mul_pos (div_pos hsq hy) (firstExt_pos ha hy)) (firstExt_pos hb.le hy)
  have hz : firstExt b 0 = 0 := by simp [firstExt, Real.zero_rpow hb.ne']
  have hW0 : W 0 = 0 := by simp [W, scaledSlope, hz]
  have hw := hmono (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx.le hx
  rw [hW0] at hw
  have hder (c : ℝ) (hc : 0 ≤ c) :
      HasDerivAt (besselI c) (c / x * firstExt c x + firstExt (c + 1) x) x := by
    refine (firstExt_deriv hc hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact first_kind hy
  rw [(hder a ha).deriv, (hder b hb.le).deriv, first_kind hx, first_kind hx]
  change (a / x * firstExt a x + firstExt (a + 1) x) / firstExt a x <
    (b / x * firstExt b x + firstExt (b + 1) x) / firstExt b x
  apply (div_lt_div_iff₀ (firstExt_pos ha hx) (firstExt_pos hb.le hx)).2
  apply (mul_lt_mul_iff_right₀ hx).mp
  dsimp only [W] at hw
  rw [scaledSlope_eq hx (a := a), scaledSlope_eq hx (a := b)] at hw
  convert sub_pos.mp hw using 1 <;> ring

private abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def weight (a x t : ℝ) := Real.exp (-x * Real.cosh t) * Real.cosh (a * t)

private def moment (a x t : ℝ) := Real.cosh t * weight a x t

private lemma weight_pos (a x t : ℝ) : 0 < weight a x t :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

private lemma weight_continuous (a x : ℝ) : Continuous (weight a x) := by
  unfold weight
  fun_prop

private lemma moment_continuous (a x : ℝ) : Continuous (moment a x) :=
  Real.continuous_cosh.mul (weight_continuous a x)

private lemma cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma moment_bound {a m x t : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hx : m ≤ x) (ht : 0 ≤ t) :
    moment a x t ≤ Real.exp ((a + 2) ^ 2 / m) * Real.exp (-t) := by
  have ht₂ : t ^ 2 / 4 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    nlinarith [Real.quadratic_le_exp_of_nonneg ht, Real.exp_pos (-t)]
  have hquad : (a + 2) * t - m * (t ^ 2 / 4) ≤ (a + 2) ^ 2 / m := by
    apply (le_div_iff₀ hm).2
    nlinarith only [sq_nonneg (m * t - 2 * (a + 2))]
  have hxc : m * (t ^ 2 / 4) ≤ x * Real.cosh t :=
    (mul_le_mul_of_nonneg_left ht₂ hm.le).trans
      (mul_le_mul_of_nonneg_right hx (Real.cosh_pos t).le)
  calc
    moment a x t ≤ Real.exp t * (Real.exp (-x * Real.cosh t) * Real.exp (a * t)) := by
      unfold moment weight
      gcongr
      · exact cosh_le_exp_of_nonneg ht
      · exact cosh_le_exp_of_nonneg (mul_nonneg ha ht)
    _ = Real.exp ((a + 1) * t - x * Real.cosh t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hquad, hxc]

private lemma envelope_integrable (a m : ℝ) :
    Integrable (fun t => Real.exp ((a + 2) ^ 2 / m) * Real.exp (-t)) positiveMeasure := by
  have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  simpa only [neg_mul, one_mul] using h.const_mul (Real.exp ((a + 2) ^ 2 / m))

private lemma weight_integrable {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    Integrable (weight a x) positiveMeasure := by
  apply (envelope_integrable a x).mono' (weight_continuous a x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  rw [Real.norm_of_nonneg (weight_pos a x t).le]
  apply le_trans _ (moment_bound ha hx le_rfl ht.le)
  exact le_mul_of_one_le_left (weight_pos a x t).le (Real.one_le_cosh _)

/-- Differentiation under the integral inserts the factor minus cosh. -/
private lemma second_deriv {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    Integrable (moment a x) positiveMeasure ∧
      HasDerivAt (besselK a) (-(∫ t, moment a x t ∂positiveMeasure)) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := positiveMeasure) (F := weight a) (F' := fun y t => -moment a y t)
    (x₀ := x) (s := Ioi (x / 2))
    (bound := fun t => Real.exp ((a + 2) ^ 2 / (x / 2)) * Real.exp (-t))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => (weight_continuous a y).aestronglyMeasurable)
    (weight_integrable ha hx) (moment_continuous a x).neg.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht y hy
      have hn : 0 ≤ moment a y t := mul_nonneg (Real.cosh_pos t).le (weight_pos a y t).le
      rw [norm_neg, Real.norm_of_nonneg hn]
      exact moment_bound ha (by positivity) hy.le ht.le)
    (envelope_integrable a (x / 2))
    (Eventually.of_forall fun t y _ => by
      have hlin : HasDerivAt (fun u : ℝ => -u * Real.cosh t) (-Real.cosh t) y := by
        simpa using (hasDerivAt_id y).neg.mul_const (Real.cosh t)
      have hExp : HasDerivAt (fun u : ℝ => Real.exp (-u * Real.cosh t))
          (Real.exp (-y * Real.cosh t) * -Real.cosh t) y :=
        (Real.hasDerivAt_exp _).comp y hlin
      apply (hExp.mul_const (Real.cosh (a * t))).congr_deriv
      unfold moment weight
      ring)
  refine ⟨integrable_neg_iff.mp ?_, ?_⟩
  · exact h.1
  ·
    change HasDerivAt (fun y => ∫ t, weight a y t ∂positiveMeasure)
      (-(∫ t, moment a x t ∂positiveMeasure)) x
    simpa only [integral_neg] using h.2

private lemma integral_pos_on_positive {f : ℝ → ℝ} (hc : Continuous f)
    (hi : Integrable f positiveMeasure) (hn : ∀ t : ℝ, 0 < t → 0 ≤ f t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (h₀ : 0 < f t₀) : 0 < ∫ t, f t ∂positiveMeasure := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae (s := Ioi 0) ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hn t ht
  · exact IsOpen.measure_pos volume (hc.isOpen_support.inter isOpen_Ioi)
      ⟨t₀, h₀.ne', ht₀⟩

private lemma cosh_ratio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictMonoOn (fun t => Real.cosh (b * t) / Real.cosh (a * t)) (Ici 0) := by
  have hcont (c : ℝ) : Continuous (fun t : ℝ => Real.cosh (c * t)) := by fun_prop
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    ((hcont b).div (hcont a) (fun t => (Real.cosh_pos (a * t)).ne')).continuousOn
  rw [interior_Ici]
  intro t ht
  have ht' : 0 < t := ht
  have hder (c : ℝ) : HasDerivAt (fun y => Real.cosh (c * y)) (Real.sinh (c * t) * c) t := by
    have hlin : HasDerivAt (fun y => c * y) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    exact (Real.hasDerivAt_cosh (c * t)).comp t hlin
  have hcb := Real.cosh_pos (b * t)
  have hca := Real.cosh_pos (a * t)
  have hs : Real.sinh (a * t) / Real.cosh (a * t) < Real.sinh (b * t) / Real.cosh (b * t) := by
    apply (div_lt_div_iff₀ hca hcb).2
    have hp : 0 < Real.sinh (b * t - a * t) :=
      Real.sinh_pos_iff.mpr (sub_pos.mpr (mul_lt_mul_of_pos_right hab ht'))
    rw [Real.sinh_sub] at hp
    linarith only [hp, mul_comm (Real.sinh (a * t)) (Real.cosh (b * t))]
  have hn : 0 ≤ Real.sinh (a * t) := Real.sinh_nonneg_iff.mpr (mul_nonneg ha ht'.le)
  have h : (Real.sinh (a * t) * a) / Real.cosh (a * t) <
      (Real.sinh (b * t) * b) / Real.cosh (b * t) := by
    calc
      _ = a * (Real.sinh (a * t) / Real.cosh (a * t)) := by ring
      _ ≤ b * (Real.sinh (a * t) / Real.cosh (a * t)) :=
        mul_le_mul_of_nonneg_right hab.le (div_nonneg hn hca.le)
      _ < b * (Real.sinh (b * t) / Real.cosh (b * t)) :=
        mul_lt_mul_of_pos_left hs (ha.trans_lt hab)
      _ = _ := by ring
  rw [((hder b).div (hder a) hca.ne').deriv]
  apply div_pos _ (sq_pos_of_pos hca)
  apply sub_pos.mpr
  rw [mul_comm (Real.cosh (b * t))]
  exact (div_lt_div_iff₀ hca hcb).mp h

/-- Tilting the integral by the increasing ratio of hyperbolic cosines increases the mean of cosh. -/
private lemma second_mono {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : 0 < x) :
    deriv (besselK b) x / besselK b x < deriv (besselK a) x / besselK a x := by
  have hb : 0 ≤ b := ha.trans hab.le
  obtain ⟨hMa, hDa⟩ := second_deriv ha hx
  obtain ⟨hMb, hDb⟩ := second_deriv hb hx
  have hWa := weight_integrable ha hx
  have hWb := weight_integrable hb hx
  have hpos (c : ℝ) (hc : Integrable (weight c x) positiveMeasure) :
      0 < besselK c x :=
    integral_pos_on_positive (weight_continuous c x) hc (fun t _ => (weight_pos c x t).le)
      zero_lt_one (weight_pos c x 1)
  have hKa := hpos a hWa
  have hKb := hpos b hWb
  let m := (∫ t, moment a x t ∂positiveMeasure) / besselK a x
  have hm : 1 ≤ m := by
    apply (le_div_iff₀ hKa).2
    rw [one_mul]
    exact setIntegral_mono_on hWa hMa measurableSet_Ioi
      (fun t _ => le_mul_of_one_le_left (weight_pos a x t).le (Real.one_le_cosh t))
  let t₀ := Real.arcosh m
  have ht₀ : 0 ≤ t₀ := Real.arcosh_nonneg hm
  let ratio (t : ℝ) := Real.cosh (b * t) / Real.cosh (a * t)
  let q := ratio t₀
  have hratio : StrictMonoOn ratio (Ici 0) := cosh_ratio_mono ha hab
  have hcosh : Real.cosh t₀ = m := Real.cosh_arcosh hm
  let g (t : ℝ) := (moment b x t - m * weight b x t) -
    q * (moment a x t - m * weight a x t)
  have hg (t : ℝ) : g t = (Real.cosh t - Real.cosh t₀) * (ratio t - ratio t₀) * weight a x t := by
    rw [hcosh]
    have he : ratio t * weight a x t = weight b x t := by
      dsimp only [ratio, weight]
      field_simp [(Real.cosh_pos (a * t)).ne']
    dsimp only [g, moment]
    change _ - ratio t₀ * _ = _
    linear_combination -(Real.cosh t - m) * he
  have hgn (t : ℝ) (ht : 0 < t) : 0 ≤ g t := by
    rw [hg]
    apply mul_nonneg _ (weight_pos a x t).le
    rcases le_total t t₀ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.cosh_strictMonoOn.monotoneOn ht.le ht₀ h))
        (sub_nonpos.mpr (hratio.monotoneOn ht.le ht₀ h))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.cosh_strictMonoOn.monotoneOn ht₀ ht.le h))
        (sub_nonneg.mpr (hratio.monotoneOn ht₀ ht.le h))
  have hgt : 0 < g (t₀ + 1) := by
    rw [hg]
    have ht : t₀ + 1 ∈ Ici 0 := by change 0 ≤ t₀ + 1; linarith
    have hlt : t₀ < t₀ + 1 := by linarith
    exact mul_pos (mul_pos (sub_pos.mpr (Real.cosh_strictMonoOn ht₀ ht hlt))
      (sub_pos.mpr (hratio ht₀ ht hlt))) (weight_pos a x _)
  have hgc : Continuous g :=
    ((moment_continuous b x).sub (continuous_const.mul (weight_continuous b x))).sub
      (continuous_const.mul ((moment_continuous a x).sub
        (continuous_const.mul (weight_continuous a x))))
  have hia : Integrable (fun t => moment a x t - m * weight a x t) positiveMeasure :=
    hMa.sub (hWa.const_mul m)
  have hib : Integrable (fun t => moment b x t - m * weight b x t) positiveMeasure :=
    hMb.sub (hWb.const_mul m)
  have hgi : Integrable g positiveMeasure := hib.sub (hia.const_mul q)
  have hp := integral_pos_on_positive hgc hgi hgn (show 0 < t₀ + 1 by linarith) hgt
  dsimp only [g] at hp
  rw [integral_sub hib (hia.const_mul q), integral_const_mul,
    integral_sub hMb (hWb.const_mul m), integral_sub hMa (hWa.const_mul m),
    integral_const_mul, integral_const_mul] at hp
  change 0 < ((∫ t, moment b x t ∂positiveMeasure) - m * besselK b x) -
    q * ((∫ t, moment a x t ∂positiveMeasure) - m * besselK a x) at hp
  have hmK : m * besselK a x = ∫ t, moment a x t ∂positiveMeasure :=
    div_mul_cancel₀ _ hKa.ne'
  rw [hmK, sub_self, mul_zero, sub_zero] at hp
  have hlt : m < (∫ t, moment b x t ∂positiveMeasure) / besselK b x :=
    (lt_div_iff₀ hKb).mpr (sub_pos.mp hp)
  rw [hDb.deriv, hDa.deriv, neg_div, neg_div]
  exact neg_lt_neg hlt

end

end OMA.BesselOrder

open OMA.BesselOrder

theorem OMA.solution : type_of% @OMA.S_mo_54206.main := by
  intro a b x ha hab hx
  exact ⟨first_mono ha hab hx, second_mono ha hab hx⟩
