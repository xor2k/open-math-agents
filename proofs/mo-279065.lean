import OMAStatements.S_mo_279065

open MeasureTheory Set Filter
open scoped Topology

namespace OMA
namespace Mo279065

private noncomputable def poch (a : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval a

private noncomputable def binCoeff (a : ℝ) (n : ℕ) : ℝ :=
  poch (-a) n / (n.factorial : ℝ)

private noncomputable def gaussCoeff (a : ℝ) (n : ℕ) : ℝ :=
  binCoeff a n * (a / (a + n))

private lemma poch_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < poch a n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    unfold poch at *
    rw [ascPochhammer_succ_eval]
    positivity

private lemma poch_shift (a : ℝ) (n : ℕ) :
    poch a n * (a + n) = a * poch (a + 1) n := by
  unfold poch
  rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left]
  simp

private lemma gamma_shift {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.Gamma (a + n) = Real.Gamma a * poch a n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih]
    simp only [poch, ascPochhammer_succ_eval]
    ring

private lemma gauss_eq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ₂F₁ (-a) a (a + 1) x = ∑' n : ℕ, gaussCoeff a n * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  apply tsum_congr
  intro n
  simp only [smul_eq_mul, gaussCoeff, binCoeff]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpoch := (poch_pos (show 0 < a + 1 by positivity) n).ne'
  have han : a + (n : ℝ) ≠ 0 := by positivity
  change ((n.factorial : ℝ)⁻¹ * poch (-a) n * poch a n * (poch (a + 1) n)⁻¹) *
    x ^ n = poch (-a) n / (n.factorial : ℝ) * (a / (a + n)) * x ^ n
  field_simp
  linear_combination poch (-a) n * x ^ n * poch_shift a n

private lemma binomial_term (a x : ℝ) (n : ℕ) :
    (binomialSeries ℝ a) n (fun _ ↦ -x) = binCoeff a n * x ^ n := by
  rw [binomialSeries_eq_ordinaryHypergeometricSeries (b := (1 : ℝ))
    (by intro k; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith :
      ∀ k : ℕ, (k : ℝ) ≠ -(1 : ℝ))]
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def,
    neg_apply, ContinuousLinearMap.id_apply, neg_neg, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
  have h := (poch_pos zero_lt_one n).ne'
  change ((n.factorial : ℝ)⁻¹ * poch (-a) n * poch 1 n * (poch 1 n)⁻¹) *
    x ^ n = binCoeff a n * x ^ n
  rw [mul_inv_cancel_right₀ h]
  unfold binCoeff
  ring

private lemma neg_mem_eball {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    -x ∈ Metric.eball (0 : ℝ) 1 := by
  rw [← ENNReal.coe_one, Metric.eball_coe, Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg,
    abs_of_nonneg hx.1]
  simpa using hx.2

private lemma binomial_hasSum (a : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ binCoeff a n * x ^ n) ((1 - x) ^ a) := by
  simpa only [sub_zero, binomial_term, ← sub_eq_add_neg] using
    (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub (neg_mem_eball hx)

private lemma binomial_norm_summable (a : ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ‖binCoeff a n * x ^ n‖) := by
  have hball : -x ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ a).radius :=
    Metric.eball_subset_eball binomialSeries_radius_ge_one (neg_mem_eball hx)
  simpa only [binomial_term] using (binomialSeries ℝ a).summable_norm_apply hball

private lemma integral_series {r : ℝ} (hr : 0 ≤ r) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {bound : ℕ → ℝ} (hb : Summable bound) (hF : ∀ n, Continuous (F n))
    (hbound : ∀ n x, x ∈ Ioc 0 r → ‖F n x‖ ≤ bound n)
    (hseries : ∀ x ∈ Ioc 0 r, HasSum (fun n ↦ F n x) (f x)) :
    HasSum (fun n ↦ ∫ x in (0 : ℝ)..r, F n x) (∫ x in (0 : ℝ)..r, f x) := by
  simp only [intervalIntegral.integral_of_le hr]
  exact hasSum_integral_of_dominated_convergence (fun n _ ↦ bound n)
    (fun n ↦ (hF n).aestronglyMeasurable)
    (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (hbound n)))
    (Eventually.of_forall (fun _ ↦ hb)) (integrable_const _)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hseries))

-- The real beta integral is obtained by taking real parts.
-- adapted from `integral_inv_sqrt_pow_four_add_one` in oeis-a039661.lean
private lemma real_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ t in (0 : ℝ)..1, t ^ (u - 1) * (1 - t) ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, ← Complex.betaIntegral_eq_Gamma_mul_div _
      _ (by simpa using hu) (by simpa using hv)]
  rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  push_cast
  rw [Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
  push_cast
  rfl

private lemma rpow_beta {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * b - 1) * (1 - r ^ (2 : ℕ)) ^ a) =
      Real.Gamma b * Real.Gamma (a + 1) / (2 * Real.Gamma (b + a + 1)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (b - 1) * (1 - t) ^ a
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := (1 : ℝ)) (g := g) (f := fun r ↦ r ^ (2 : ℕ))
    (f' := fun r ↦ 2 * r)
    (by fun_prop)
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r))
    (fun r hr ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hr; exact mul_nonneg (by norm_num) hr.1.le)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow] at hs
  have hcongr :
      (∫ r in (0 : ℝ)..1, (g ∘ (fun r : ℝ ↦ r ^ (2 : ℕ))) r * (2 * r)) =
        2 * ∫ r in (0 : ℝ)..1, r ^ (2 * b - 1) * (1 - r ^ (2 : ℕ)) ^ a := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro r hr
    have hsq : (r ^ (2 : ℕ)) ^ (b - 1) * r = r ^ (2 * b - 1) := by
      rw [← Real.rpow_natCast_mul hr.1.le, ← Real.rpow_add_one hr.1.ne']
      congr 1
      push_cast
      ring
    dsimp [g]
    linear_combination 2 * (1 - r ^ (2 : ℕ)) ^ a * hsq
  rw [hcongr] at hs
  have hbeta := real_beta hb (show 0 < a + 1 by positivity)
  rw [add_sub_cancel_right] at hbeta
  change _ = (∫ r in (0 : ℝ)..1, r ^ (b - 1) * (1 - r) ^ a) at hs
  rw [hbeta, ← add_assoc] at hs
  linarith only [hs, show Real.Gamma b * Real.Gamma (a + 1) /
    (2 * Real.Gamma (b + a + 1)) =
      (Real.Gamma b * Real.Gamma (a + 1) / Real.Gamma (b + a + 1)) / 2 by ring]

private lemma gauss_summable {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ico (0 : ℝ) 1) :
    Summable (fun n ↦ ‖gaussCoeff a n * x ^ n‖) := by
  refine (binomial_norm_summable a hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  have h : a / (a + (n : ℝ)) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (le_add_of_nonneg_right (Nat.cast_nonneg n))⟩
  rw [gaussCoeff, mul_right_comm, norm_mul, Real.norm_of_nonneg h.1]
  exact mul_le_of_le_one_right (norm_nonneg _) h.2

private lemma quadratic_series {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z)
    {c : ℕ → ℝ} {w f : ℝ → ℝ} (hw : Continuous w)
    (hw_bound : ∀ x ∈ Ioc 0 r, ‖w x‖ ≤ 1)
    (hc : Summable (fun n ↦ ‖c n * (z * r ^ (2 : ℕ)) ^ n‖))
    (hf : ∀ x ∈ Ioc 0 r, HasSum (fun n ↦ c n * (z * x ^ (2 : ℕ)) ^ n) (f x)) :
    HasSum (fun n ↦ ∫ x in (0 : ℝ)..r, w x * (c n * (z * x ^ (2 : ℕ)) ^ n))
      (∫ x in (0 : ℝ)..r, w x * f x) := by
  refine integral_series hr hc (fun n ↦ ?_) (fun n x hx ↦ ?_) ?_
  · fun_prop
  · have hsq : x ^ (2 : ℕ) ≤ r ^ (2 : ℕ) := pow_le_pow_left₀ hx.1.le hx.2 _
    have hpow : (z * x ^ (2 : ℕ)) ^ n ≤ (z * r ^ (2 : ℕ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hz) _
    rw [norm_mul, norm_mul (c n), norm_mul (c n),
      Real.norm_of_nonneg (by positivity : 0 ≤ (z * x ^ (2 : ℕ)) ^ n),
      Real.norm_of_nonneg (by positivity : 0 ≤ (z * r ^ (2 : ℕ)) ^ n)]
    exact (mul_le_of_le_one_left (by positivity) (hw_bound x hx)).trans
      (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
  · exact fun x hx ↦ (hf x hx).mul_left (w x)

private lemma quadratic_mem {x r z : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hxr : x ≤ r)
    (h : z * r ^ (2 : ℕ) < 1) : z * x ^ (2 : ℕ) ∈ Ico (0 : ℝ) 1 :=
  ⟨by positivity, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxr _) hz).trans_lt h⟩

private lemma quadratic_rpow {x : ℝ} (hx : 0 < x) (s : ℝ) (n : ℕ) :
    x ^ s * (x ^ (2 : ℕ)) ^ n = x ^ (s + 2 * n) := by
  rw [← pow_mul, ← Real.rpow_add_natCast hx.ne', Nat.cast_mul]
  norm_num

private lemma rpow_norm_le_one {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) :
    ‖x ^ s‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
  exact Real.rpow_le_one hx.1 hx.2 hs

private noncomputable def kernel (d z x : ℝ) : ℝ :=
  x ^ (d - 1) * (1 - z * x ^ (2 : ℕ)) ^ (d / 2)

private noncomputable def primitive (d z r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, kernel d z x

private lemma kernel_continuous {d : ℝ} (hd : 1 ≤ d) (z : ℝ) :
    Continuous (kernel d z) := by
  exact (continuous_id.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hd))).mul
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).rpow_const
      (fun _ ↦ Or.inr (by linarith)))

private lemma primitive_deriv {d : ℝ} (hd : 1 ≤ d) (z r : ℝ) :
    HasDerivAt (primitive d z) (kernel d z r) r := by
  have h := kernel_continuous hd z
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private lemma primitive_eq {d z r : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z)
    (hr : r ∈ Ioc (0 : ℝ) 1) (harg : z * r ^ (2 : ℕ) < 1) :
    primitive d z r = r ^ d / d *
      ₂F₁ (-(d / 2)) (d / 2) (d / 2 + 1) (z * r ^ (2 : ℕ)) := by
  have ha : 0 < d / 2 := by linarith
  have hseries := quadratic_series (w := fun x : ℝ ↦ x ^ (d - 1)) hr.1.le hz
    (continuous_id.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hd)))
    (fun x hx ↦ rpow_norm_le_one ⟨hx.1.le, hx.2.trans hr.2⟩ (sub_nonneg.mpr hd))
    (binomial_norm_summable (d / 2) ⟨by positivity, harg⟩)
    (fun x hx ↦ binomial_hasSum (d / 2) (quadratic_mem hz hx.1.le hx.2 harg))
  change HasSum _ (primitive d z r) at hseries
  have hterm (n : ℕ) :
      (∫ x in (0 : ℝ)..r, x ^ (d - 1) *
        (binCoeff (d / 2) n * (z * x ^ (2 : ℕ)) ^ n)) =
        r ^ d / d * (gaussCoeff (d / 2) n * (z * r ^ (2 : ℕ)) ^ n) := by
    have hint :
        (∫ x in (0 : ℝ)..r, x ^ (d - 1) *
          (binCoeff (d / 2) n * (z * x ^ (2 : ℕ)) ^ n)) =
          binCoeff (d / 2) n * z ^ n * ∫ x in (0 : ℝ)..r, x ^ (d + 2 * n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_Ioo_of_le hr.1.le
      intro x hx
      dsimp only
      rw [mul_pow, show d + 2 * (n : ℝ) - 1 = (d - 1) + 2 * n by ring,
        ← quadratic_rpow hx.1]
      ring
    have hn : 0 < d + 2 * (n : ℝ) := by positivity
    rw [hint, integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hn.ne', sub_zero, ← quadratic_rpow hr.1, gaussCoeff, mul_pow]
    have hd0 : d ≠ 0 := (show 0 < d by linarith).ne'
    have hd2 : d / 2 + (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [gauss_eq ha, ← tsum_mul_left, ← hseries.tsum_eq]
  exact tsum_congr hterm

private lemma gaussCoeff_poch {a : ℝ} (ha : 0 < a) (n : ℕ) :
    gaussCoeff a n = binCoeff a n * (poch a n / poch (a + 1) n) := by
  have h1 : a + (n : ℝ) ≠ 0 := by positivity
  have h2 := (poch_pos (show 0 < a + 1 by positivity) n).ne'
  rw [gaussCoeff]
  congr 1
  apply (div_eq_div_iff h1 h2).2
  exact (poch_shift a n).symm

private lemma reg_integral {d z : ℝ} (hd : 1 ≤ d) (hz : z ∈ Ico (0 : ℝ) 1) :
    let a := d / 2
    (∫ r in (0 : ℝ)..1, r ^ (2 * d - 1) * (1 - r ^ (2 : ℕ)) ^ a *
      ₂F₁ (-a) a (a + 1) (z * r ^ (2 : ℕ))) =
      Real.Gamma d * Real.Gamma (a + 1) ^ 2 / 2 *
        S_mo_279065.regThree (-a) a d (a + 1) (d + a + 1) z := by
  let a := d / 2
  change (∫ r in (0 : ℝ)..1, r ^ (2 * d - 1) * (1 - r ^ (2 : ℕ)) ^ a *
      ₂F₁ (-a) a (a + 1) (z * r ^ (2 : ℕ))) = _
  have hd0 : 0 < d := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 0 < a + 1 := by positivity
  have hd2 : 0 ≤ 2 * d - 1 := by linarith
  have hz1 : z * (1 : ℝ) ^ (2 : ℕ) < 1 := by simpa using hz.2
  have hseries := quadratic_series
    (f := fun x ↦ ₂F₁ (-a) a (a + 1) (z * x ^ (2 : ℕ)))
    (w := fun x : ℝ ↦ x ^ (2 * d - 1) * (1 - x ^ (2 : ℕ)) ^ a)
    (r := 1) zero_le_one hz.1
    ((continuous_id.rpow_const (fun _ ↦ Or.inr hd2)).mul
      ((continuous_const.sub (continuous_id.pow 2)).rpow_const
        (fun _ ↦ Or.inr ha.le)))
    (fun x hx ↦ by
      have hsq : x ^ (2 : ℕ) ≤ 1 := pow_le_one₀ hx.1.le hx.2
      rw [norm_mul]
      exact mul_le_one₀ (rpow_norm_le_one ⟨hx.1.le, hx.2⟩ hd2)
        (norm_nonneg _) (rpow_norm_le_one ⟨sub_nonneg.mpr hsq, sub_le_self _ (sq_nonneg _)⟩ ha.le))
    (gauss_summable ha ⟨mul_nonneg hz.1 (sq_nonneg _), hz1⟩)
    (fun x hx ↦ by
      have h := quadratic_mem hz.1 hx.1.le hx.2 hz1
      rw [gauss_eq ha]
      exact (gauss_summable ha h).of_norm.hasSum)
  have hterm (n : ℕ) :
      (∫ x in (0 : ℝ)..1, x ^ (2 * d - 1) * (1 - x ^ (2 : ℕ)) ^ a *
        (gaussCoeff a n * (z * x ^ (2 : ℕ)) ^ n)) =
      gaussCoeff a n * z ^ n *
        (Real.Gamma (d + n) * Real.Gamma (a + 1) /
          (2 * Real.Gamma (d + a + 1 + n))) := by
    have hbeta := rpow_beta (b := d + n) (by positivity) ha
    rw [show d + (n : ℝ) + a + 1 = d + a + 1 + n by ring] at hbeta
    rw [← hbeta, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    dsimp only
    rw [mul_pow, show 2 * (d + (n : ℝ)) - 1 = (2 * d - 1) + 2 * n by ring,
      ← quadratic_rpow hx.1]
    ring
  rw [← hseries.tsum_eq, S_mo_279065.regThree, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [hterm, gaussCoeff_poch ha, binCoeff, gamma_shift hd0 n]
  change
    poch (-a) n / (n.factorial : ℝ) * (poch a n / poch (a + 1) n) * z ^ n *
      (Real.Gamma d * poch d n * Real.Gamma (a + 1) /
        (2 * Real.Gamma (d + a + 1 + n))) =
    Real.Gamma d * Real.Gamma (a + 1) ^ 2 / 2 *
      (poch (-a) n * poch a n * poch d n /
        ((n.factorial : ℝ) * Real.Gamma (a + 1 + n) * Real.Gamma (d + a + 1 + n)) *
        z ^ n)
  rw [gamma_shift ha1 n]
  have hG1 := (Real.Gamma_pos_of_pos ha1).ne'
  have hG2 := (Real.Gamma_pos_of_pos (show 0 < d + a + 1 + n by positivity)).ne'
  have hp := (poch_pos ha1 n).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private lemma primitive_mul_kernel {d z : ℝ} (hd : 1 ≤ d) (hz : z ∈ Icc (0 : ℝ) 1)
    (w : ℝ) :
    d * (∫ r in (0 : ℝ)..1, primitive d z r * kernel d w r) =
      ∫ r in (0 : ℝ)..1, r ^ (2 * d - 1) *
        ₂F₁ (-(d / 2)) (d / 2) (d / 2 + 1) (z * r ^ (2 : ℕ)) *
        (1 - w * r ^ (2 : ℕ)) ^ (d / 2) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro r hr
  have hsq : r ^ (2 : ℕ) < 1 := pow_lt_one₀ hr.1.le hr.2 (by decide)
  have harg : z * r ^ (2 : ℕ) < 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) hz.2).trans_lt hsq
  have hp : r ^ d * r ^ (d - 1) = r ^ (2 * d - 1) := by
    rw [← Real.rpow_add hr.1]
    congr 1
    ring
  dsimp only
  rw [primitive_eq hd hz.1 ⟨hr.1, hr.2.le⟩ harg, kernel, ← hp]
  have hd0 : d ≠ 0 := (show 0 < d by linarith).ne'
  field_simp

private lemma primitive_one {d : ℝ} (hd : 1 ≤ d) :
    primitive d 1 1 = Real.Gamma (d / 2 + 1) ^ 2 * Real.Gamma d /
      Real.Gamma (d + 1) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have ha : 0 < d / 2 := by positivity
  unfold primitive kernel
  simp only [one_mul]
  have h := rpow_beta (b := d / 2) (a := d / 2) ha ha
  rw [show 2 * (d / 2) - 1 = d - 1 by ring,
    show d / 2 + d / 2 + 1 = d + 1 by ring] at h
  rw [h, Real.Gamma_add_one ha.ne', Real.Gamma_add_one hd0.ne']
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hGd := (Real.Gamma_pos_of_pos hd0).ne'
  field_simp

-- Integration by parts exchanges the two incomplete beta primitives.
private lemma integral_identity {d z : ℝ} (hd : 1 ≤ d) (hz : z ∈ Ico (0 : ℝ) 1) :
    let a := d / 2
    (∫ r in (0 : ℝ)..1, r ^ (2 * d - 1) *
      ₂F₁ (-a) a (a + 1) (r ^ (2 : ℕ)) * (1 - z * r ^ (2 : ℕ)) ^ a) =
      Real.Gamma (a + 1) ^ 2 * Real.Gamma d / Real.Gamma (d + 1) ^ 2 *
        ₂F₁ (-a) a (a + 1) z -
      Real.Gamma d * Real.Gamma (a + 1) ^ 2 / 2 *
        S_mo_279065.regThree (-a) a d (a + 1) (d + a + 1) z := by
  dsimp only
  have hp :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (fun r _ ↦ (primitive_deriv hd 1 r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (primitive_deriv hd z r).continuousAt.continuousWithinAt)
      (fun r _ ↦ primitive_deriv hd 1 r)
      (fun r _ ↦ primitive_deriv hd z r)
      ((kernel_continuous hd 1).intervalIntegrable _ _)
      ((kernel_continuous hd z).intervalIntegrable _ _)
  have hzero (t : ℝ) : primitive d t 0 = 0 := intervalIntegral.integral_same
  rw [hzero, zero_mul, sub_zero] at hp
  have hleft := primitive_mul_kernel hd (z := 1) ⟨zero_le_one, le_rfl⟩ z
  simp only [one_mul] at hleft
  rw [← hleft, hp, mul_sub]
  have hb := primitive_eq hd hz.1 (r := 1) ⟨zero_lt_one, le_rfl⟩ (by simpa using hz.2)
  simp only [one_pow, mul_one, Real.one_rpow] at hb
  have hboundary :
      d * (primitive d 1 1 * primitive d z 1) =
        Real.Gamma (d / 2 + 1) ^ 2 * Real.Gamma d / Real.Gamma (d + 1) ^ 2 *
          ₂F₁ (-(d / 2)) (d / 2) (d / 2 + 1) z := by
    rw [primitive_one hd, hb]
    have hd0 : d ≠ 0 := (show 0 < d by linarith).ne'
    field_simp
  rw [hboundary]
  congr 1
  have hright := primitive_mul_kernel hd (z := z) ⟨hz.1, hz.2.le⟩ 1
  simp only [one_mul] at hright
  simp_rw [mul_comm (kernel d 1 _)]
  rw [hright, ← reg_integral hd hz]
  apply intervalIntegral.integral_congr
  intro r _
  ring

end Mo279065
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_279065.main := by
  intro d ε hd hε₀ hε₁
  dsimp only
  have hz : ε ^ (2 : ℕ) ∈ Ico (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_lt_one₀ hε₀.le hε₁ (by decide)⟩
  rw [show (d + 2) / 2 = d / 2 + 1 by ring, OMA.Mo279065.integral_identity hd hz,
    show 3 * d / 2 + 1 = d + d / 2 + 1 by ring]
  have hΓ : Real.Gamma (d + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp
  ring
