import OMAStatements.S_mo_487088

open Filter Set Complex MeasureTheory Asymptotics
open scoped Topology BigOperators

namespace OMA.Mo487088

noncomputable section

private def partialSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

private def transform (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * mellin (partialSum a) (-s)

private theorem partialSum_locallyIntegrable (a : ℕ → ℂ) :
    LocallyIntegrableOn (partialSum a) (Ioi 0) := by
  apply LocallyIntegrableOn.mono_set _ Ioi_subset_Ici_self
  change LocallyIntegrableOn (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) (Ici 0)
  simpa only [one_mul] using locallyIntegrableOn_mul_sum_Icc (m := 1) a
    (a := 0) le_rfl (locallyIntegrableOn_const (1 : ℂ))

private theorem transform_data {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ioi 0))
    (hzero : ∀ x < 1, f x = 0)
    (hg : ∀ d : ℝ, 0 < d → f =O[atTop] fun x ↦ x ^ d)
    {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent f (-s) ∧ DifferentiableAt ℂ (mellin f) (-s) := by
  have hbot : f =O[𝓝[>] (0 : ℝ)] fun x ↦ x ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    exact ((show ∀ᶠ x : ℝ in 𝓝 0, x < 1 from Iio_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds).mono
      fun x hx ↦ (hzero x hx).symm
  have htop : f =O[atTop] fun x ↦ x ^ (-(-s.re / 2)) := hg _ (by linarith)
  have hlo : -s.re - 1 < (-s).re := by simp
  have hhi : (-s).re < -s.re / 2 := by simp only [neg_re]; linarith
  exact ⟨mellinConvergent_of_isBigO_rpow hf htop hhi hbot hlo,
    mellin_differentiableAt_of_isBigO_rpow hf htop hhi hbot hlo⟩

private theorem log_growth {f : ℝ → ℂ} {K C : ℝ}
    (h : ∀ᶠ x in atTop, ‖f x‖ ≤ K + C * Real.log x) (d : ℝ) (hd : 0 < d) :
    f =O[atTop] fun x ↦ x ^ d := by
  have hconst : (fun _ : ℝ ↦ K) =O[atTop] fun x ↦ x ^ d :=
    isBigO_iff.mpr ⟨‖K‖, by
      filter_upwards [(tendsto_rpow_atTop hd).eventually_ge_atTop 1] with x hx
      exact le_mul_of_one_le_right (norm_nonneg _) (hx.trans (Real.le_norm_self _))⟩
  have hlog := (isLittleO_log_rpow_atTop hd).isBigO.const_mul_left C
  have hbound := hconst.add hlog
  obtain ⟨c, hc⟩ := isBigO_iff.mp hbound
  exact isBigO_iff.mpr ⟨c, by
    filter_upwards [h, hc] with x hx hcx
    exact hx.trans ((Real.le_norm_self _).trans hcx)⟩

private theorem mellin_eq_setIntegral {f : ℝ → ℂ} (hzero : ∀ x ≤ 1, f x = 0) (s : ℂ) :
    mellin f s = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * f x := by
  simp only [mellin, smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 1 < x
  · simp [hx, zero_lt_one.trans hx]
  · simp [hx, hzero x (le_of_not_gt hx)]

private theorem mellin_partialSum {a : ℕ → ℂ} (s : ℂ) :
    mellin (partialSum a) s =
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * partialSum a x := by
  have hzero : ∀ x < 1, partialSum a x = 0 := fun x hx ↦ by
    simp [partialSum, Nat.floor_eq_zero.mpr hx]
  have hAE : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  simp only [mellin, smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hAE] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [not_lt.mpr hlt.le, hzero x hlt]
  · simp [hgt, zero_lt_one.trans hgt]

private def cutoff : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun _ ↦ 1)

private theorem cutoff_zero (x : ℝ) (hx : x ≤ 1) : cutoff x = 0 := by
  simp [cutoff, not_lt.mpr hx]

private theorem cutoff_one (x : ℝ) (hx : 1 < x) : cutoff x = 1 := by
  simp [cutoff, hx]

private theorem cutoff_locallyIntegrable : LocallyIntegrableOn cutoff (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun K _ hK ↦ ?_
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa [Measure.restrict_apply] using hK.measure_lt_top (μ := volume)⟩
  refine (integrable_const (1 : ℂ)).mono ?_ ?_
  · exact (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards with x
    by_cases h : 1 < x
    · simp [cutoff_one x h]
    · simp [cutoff_zero x (le_of_not_gt h)]

private theorem mellin_cutoff {s : ℂ} (hs : s.re < 0) :
    mellin cutoff s = -s⁻¹ := by
  rw [mellin_eq_setIntegral cutoff_zero]
  have h : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) * cutoff x) =
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (s - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [cutoff_one x hx, mul_one]
  rw [h, integral_Ioi_cpow_of_lt (by simp only [sub_re, one_re]; linarith) zero_lt_one]
  simp [div_eq_mul_inv]

-- Differentiating the Mellin transform of the indicator of (1, ∞) inserts a logarithm.
private theorem log_kernel (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-t - 1) * Real.log x) (Ioi 1) ∧
    (∫ x in Ioi (1 : ℝ), x ^ (-t - 1) * Real.log x) = t⁻¹ ^ 2 := by
  let s : ℂ := -(t : ℂ)
  have hs : s.re < 0 := by simpa [s] using ht
  have htop : cutoff =O[atTop] fun x ↦ x ^ (-(0 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp [cutoff_one x hx]
  have hbot : cutoff =O[𝓝[>] (0 : ℝ)] fun x ↦ x ^ (-(s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    exact ((show ∀ᶠ x : ℝ in 𝓝 0, x < 1 from Iio_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds).mono fun x hx ↦ (cutoff_zero x hx.le).symm
  obtain ⟨hint, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow cutoff_locallyIntegrable htop hs
    hbot (show s.re - 1 < s.re by linarith)
  have hne : s ≠ 0 := by intro h; simp [h] at hs
  have hinv := (hasDerivAt_inv hne).neg
  have heq : mellin cutoff =ᶠ[𝓝 s] fun w ↦ -w⁻¹ := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
        (show s ∈ {w : ℂ | w.re < 0} from hs)] with w hw using mellin_cutoff hw
  have hm := hder.unique (hinv.congr_of_eventuallyEq heq)
  have heval (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      (x : ℂ) ^ (s - 1) • (Real.log x • cutoff x) =
        ((x ^ (-t - 1) * Real.log x : ℝ) : ℂ) := by
    have hx' : 0 ≤ x := zero_le_one.trans (le_of_lt hx)
    rw [cutoff_one x hx, smul_eq_mul, real_smul, mul_one, ofReal_mul]
    congr 1
    rw [ofReal_cpow hx']
    simp [s]
  have hcomplex : IntegrableOn
      (fun x : ℝ ↦ ((x ^ (-t - 1) * Real.log x : ℝ) : ℂ)) (Ioi 1) := by
    exact (integrableOn_congr_fun heval measurableSet_Ioi).mp
      (hint.mono_set (Ioi_subset_Ioi zero_le_one))
  have hreal : IntegrableOn (fun x : ℝ ↦ x ^ (-t - 1) * Real.log x) (Ioi 1) := by
    simpa only [IntegrableOn, RCLike.re_eq_complex_re, ofReal_re] using hcomplex.re
  refine ⟨hreal, ?_⟩
  have hval : mellin (fun x ↦ Real.log x • cutoff x) s =
      Complex.ofReal (∫ x in Ioi (1 : ℝ), x ^ (-t - 1) * Real.log x) := by
    rw [mellin_eq_setIntegral (fun x hx ↦ by rw [cutoff_zero x hx, smul_zero])]
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by simpa only [smul_eq_mul] using heval x hx)
  rw [hval] at hm
  apply_fun Complex.re at hm
  simpa [s, ← ofReal_pow, ← ofReal_inv, ← ofReal_neg, ← ofReal_div, pow_succ] using hm

private theorem partialSum_bound {a : ℕ → ℂ} {L : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop,
      ‖partialSum a (n : ℝ) - L * (Real.log n : ℂ)‖ ≤ C * Real.log n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 < x →
      ‖partialSum a x - L * (Real.log x : ℂ)‖ ≤ K + C * Real.log x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let M := ∑ n ∈ Finset.Icc 1 N, ‖a n‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let K := M + ‖L‖ * (Real.log (N + 1 : ℝ) + Real.log 2)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg hM (mul_nonneg (norm_nonneg _)
      (add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
        (Real.log_nonneg (by norm_num))))
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  let m := ⌊x⌋₊
  have hm : 1 ≤ m := (Nat.one_le_floor_iff x).mpr hx.le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmx : (m : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx.le)
  have hlog := Real.log_le_log (by linarith : 0 < (m : ℝ)) hmx
  have hlog' : Real.log x ≤ Real.log m + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (zero_lt_one.trans hx)
    have hh := Nat.lt_floor_add_one x
    change x < (m : ℝ) + 1 at hh
    linarith
  by_cases hn : N ≤ m
  · have hb := hN m hn
    have he : partialSum a (m : ℝ) = partialSum a x := by simp [partialSum, m]
    rw [he] at hb
    calc
      _ = ‖(partialSum a x - L * (Real.log m : ℂ)) +
          L * ((Real.log m : ℂ) - (Real.log x : ℂ))‖ := by congr 1; ring
      _ ≤ ‖partialSum a x - L * (Real.log m : ℂ)‖ +
          ‖L * ((Real.log m : ℂ) - (Real.log x : ℂ))‖ := norm_add_le _ _
      _ ≤ C * Real.log x + ‖L‖ * Real.log 2 := by
        rw [norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlog)]
        exact add_le_add (hb.trans (mul_le_mul_of_nonneg_left hlog hC))
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      _ ≤ K + C * Real.log x := by
        dsimp [K]
        have hNlog : 0 ≤ Real.log (N + 1 : ℝ) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
        have := mul_nonneg (norm_nonneg L) hNlog
        linarith [mul_add ‖L‖ (Real.log (N + 1 : ℝ)) (Real.log 2)]
  · have hmN : m ≤ N := (le_of_not_ge hn)
    have hsum : ‖partialSum a x‖ ≤ M :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hmN) fun _ _ _ ↦ norm_nonneg _)
    have hsmall : Real.log x ≤ Real.log (N + 1 : ℝ) := by
      apply Real.log_le_log (zero_lt_one.trans hx)
      have hh := Nat.lt_floor_add_one x
      exact hh.le.trans (add_le_add_left (by exact_mod_cast hmN) 1)
    have hxlog := Real.log_nonneg hx.le
    calc
      _ ≤ ‖partialSum a x‖ + ‖L * (Real.log x : ℂ)‖ := norm_sub_le _ _
      _ ≤ M + ‖L‖ * Real.log (N + 1 : ℝ) := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hxlog]
        exact add_le_add hsum (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))
      _ ≤ K + C * Real.log x := by
        dsimp [K]
        linarith [mul_add ‖L‖ (Real.log (N + 1 : ℝ)) (Real.log 2),
          mul_nonneg (norm_nonneg L) (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)),
          mul_nonneg hC hxlog]

private def moebiusTwist (ρ : ℂ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ ρ

private theorem moebius_term (ρ s : ℂ) :
    LSeries.term (moebiusTwist ρ) s =
      LSeries.term (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (ρ + s) := by
  funext n
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [LSeries.term, if_neg hn, moebiusTwist, cpow_add _ _ hn', div_div]

-- Canceling the zeta pole at 1 lets the identity extend across the whole half-plane.
private theorem transform_moebius {ρ : ℂ} (hρ : ρ.re = 1 / 2)
    (hg : ∀ d : ℝ, 0 < d → partialSum (moebiusTwist ρ) =O[atTop] fun x ↦ x ^ d)
    {s : ℂ} (hs : 0 < s.re) (hpole : ρ + s ≠ 1) :
    riemannZeta (ρ + s) * transform (moebiusTwist ρ) s = 1 := by
  let a := moebiusTwist ρ
  let U : Set ℂ := {s | 0 < s.re}
  let Z : ℂ → ℂ := fun z ↦ ((z - 1) * (z * completedRiemannZeta₀ z - 1) + z) /
    (2 * (↑Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2 + 1))
  have hden (z : ℂ) (hz : 0 < z.re) :
      2 * (↑Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2 + 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl ?_)))
      (Gamma_ne_zero_of_re_pos ?_)
    · exact ofReal_ne_zero.mpr Real.pi_ne_zero
    · simp [div_ofNat_re]; linarith
  have hZ (z : ℂ) (hz : 0 < z.re) (hz' : z ≠ 1) :
      Z z = (z - 1) * riemannZeta z := by
    rw [riemannZeta_eq_mul_completedRiemannZeta₀]
    dsimp [Z]
    field_simp [hden z hz, show 1 - z ≠ 0 from sub_ne_zero.mpr hz'.symm]
    ring
  have hZd (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ Z z := by
    apply DifferentiableAt.div
    · exact ((differentiableAt_id.sub_const _).mul
        ((differentiableAt_id.mul (differentiable_completedZeta₀ z)).sub_const _)).add
        differentiableAt_id
    · apply DifferentiableAt.mul
      · apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg.div_const _).const_cpow
          (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
      · have hdGamma : DifferentiableAt ℂ Gamma (z / 2 + 1) := by
          apply differentiableAt_Gamma
          intro n hn
          have hr := congrArg Complex.re hn
          simp [div_ofNat_re] at hr
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact hdGamma.comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w / 2 + 1) z)
    · exact hden z hz
  have hgzero (x : ℝ) (hx : x < 1) : partialSum a x = 0 := by
    simp [partialSum, Nat.floor_eq_zero.mpr hx]
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun s ↦ Z (ρ + s) * transform a s) U := by
    intro w hw
    have hw' : 0 < w.re := hw
    have hz : 0 < (ρ + w).re := by rw [add_re, hρ]; linarith
    apply DifferentiableAt.differentiableWithinAt
    apply ((hZd (ρ + w) hz).comp w (differentiableAt_id.const_add _)).mul
    exact differentiableAt_id.mul
      ((transform_data (partialSum_locallyIntegrable a) hgzero hg hw').2.comp w
        differentiableAt_id.neg)
  have hright (w : ℂ) (hw : 1 / 2 < w.re) :
      Z (ρ + w) * transform a w = ρ + w - 1 := by
    have hz : 1 < (ρ + w).re := by rw [add_re, hρ]; linarith
    have hz' : ρ + w ≠ 1 := by intro he; simp [he] at hz
    have hS : LSeriesSummable (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (ρ + w) :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz
    have hSa : LSeriesSummable a w := by
      simpa only [LSeriesSummable, a, moebius_term] using hS
    have hO := (hg (w.re / 2) (by linarith)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hO' : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop]
        fun n ↦ (n : ℝ) ^ (w.re / 2) := by
      simpa [Function.comp_def, partialSum, a] using hO
    have hT : transform a w = LSeries a w := by
      rw [transform, mellin_partialSum, LSeries_eq_mul_integral a (r := w.re / 2)
        (by linarith) (by linarith) hSa hO', neg_add']
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      exact mul_comm _ _
    have hmul := LSeries_one_mul_Lseries_moebius hz
    rw [LSeries_one_eq_riemannZeta hz] at hmul
    have hLa : LSeries a w = LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (ρ + w) :=
      congrArg (fun f : ℕ → ℂ ↦ ∑' n, f n) (moebius_term ρ w)
    rw [hZ _ (by linarith) hz', hT, hLa, mul_assoc]
    change (ρ + w - 1) * _ = _
    rw [show riemannZeta (ρ + w) *
      LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) (ρ + w) = 1 from hmul, mul_one]
  have heq : EqOn (fun s ↦ Z (ρ + s) * transform a s) (fun s ↦ ρ + s - 1) U := by
    apply (hd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_univ_iff_differentiable.mpr
        (by fun_prop : Differentiable ℂ (fun s ↦ ρ + s - 1)) |>.mono (subset_univ U))
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1)
    · change 0 < (1 : ℂ).re
      norm_num
    · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} by norm_num)] with w hw using hright w hw
  have hh := heq (show s ∈ U from hs)
  change Z (ρ + s) * transform a s = ρ + s - 1 at hh
  rw [hZ _ (by rw [add_re, hρ]; linarith) hpole, mul_assoc] at hh
  exact mul_left_cancel₀ (sub_ne_zero.mpr hpole) (hh.trans (mul_one _).symm)

-- An additive constant in a logarithmic bound contributes only O(t) to the normalized transform.
private theorem transform_bound {a : ℕ → ℂ} {L : ℂ} {K C : ℝ}
    (h : ∀ x : ℝ, 1 < x →
      ‖partialSum a x - L * (Real.log x : ℂ)‖ ≤ K + C * Real.log x)
    (hg : ∀ d : ℝ, 0 < d → partialSum a =O[atTop] fun x ↦ x ^ d)
    {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) * transform a t - L‖ ≤ K * t + C := by
  let k : ℝ → ℝ := fun x ↦ x ^ (-t - 1)
  have hk : IntegrableOn k (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hklog : IntegrableOn (fun x ↦ k x * Real.log x) (Ioi 1) := (log_kernel t ht).1
  have hkval : (∫ x in Ioi (1 : ℝ), k x) = t⁻¹ := by
    dsimp [k]
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    rw [show -t - 1 + 1 = -t by ring, neg_div_neg_eq, one_div]
  have ha0 (x : ℝ) (hx : x < 1) : partialSum a x = 0 := by
    simp [partialSum, Nat.floor_eq_zero.mpr hx]
  have hc := (transform_data (partialSum_locallyIntegrable a) ha0 hg
    (show 0 < (t : ℂ).re by simpa)).1
  have hk_eq (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :
      (x : ℂ) ^ (-(t : ℂ) - 1) = (k x : ℂ) := by
    rw [ofReal_cpow (zero_le_one.trans (le_of_lt hx))]
    simp
  have ha : IntegrableOn (fun x ↦ (k x : ℂ) * partialSum a x) (Ioi 1) := by
    refine (integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioi).mp
      (hc.mono_set (Ioi_subset_Ioi zero_le_one))
    rw [smul_eq_mul, hk_eq x hx]
  have hb : IntegrableOn (fun x ↦ (k x : ℂ) * (L * (Real.log x : ℂ))) (Ioi 1) := by
    refine (integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi).mp
      (show IntegrableOn (fun x ↦ L * Complex.ofReal (k x * Real.log x)) (Ioi 1) volume by
        exact hklog.ofReal.const_mul L)
    rw [ofReal_mul, mul_left_comm]
  have hbval : (∫ x in Ioi (1 : ℝ), (k x : ℂ) * (L * (Real.log x : ℂ))) =
      L * ((t⁻¹ ^ 2 : ℝ) : ℂ) := by
    simp_rw [mul_left_comm (k _ : ℂ) L, ← ofReal_mul, integral_const_mul,
      integral_complex_ofReal]
    exact congrArg (fun r : ℝ ↦ L * (r : ℂ)) (log_kernel t ht).2
  have hres : IntegrableOn (fun x ↦ (k x : ℂ) * (partialSum a x - L * (Real.log x : ℂ)))
      (Ioi 1) := by
    refine (integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi).mp (ha.sub hb)
    change (k x : ℂ) * partialSum a x - (k x : ℂ) * (L * (Real.log x : ℂ)) = _
    rw [mul_sub]
  have htransform : transform a t = (t : ℂ) * ∫ x in Ioi (1 : ℝ),
      (k x : ℂ) * partialSum a x := by
    rw [transform, mellin_partialSum]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by rw [hk_eq x hx])
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  calc
    _ = ‖((t : ℂ) ^ 2) * ∫ x in Ioi (1 : ℝ),
        (k x : ℂ) * (partialSum a x - L * (Real.log x : ℂ))‖ := by
      rw [htransform]
      simp_rw [mul_sub]
      rw [integral_sub ha hb, hbval]
      congr 1
      push_cast
      field_simp
    _ ≤ t ^ 2 * ∫ x in Ioi (1 : ℝ),
        ‖(k x : ℂ) * (partialSum a x - L * (Real.log x : ℂ))‖ := by
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg _)
    _ ≤ t ^ 2 * ∫ x in Ioi (1 : ℝ), K * k x + C * (k x * Real.log x) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine setIntegral_mono_on hres.norm (hk.const_mul K |>.add (hklog.const_mul C))
        measurableSet_Ioi fun x hx ↦ ?_
      have hk0 : 0 ≤ k x := Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _
      rw [norm_mul, norm_real, Real.norm_of_nonneg hk0,
        show K * k x + C * (k x * Real.log x) = k x * (K + C * Real.log x) by ring]
      exact mul_le_mul_of_nonneg_left (h x hx) hk0
    _ = K * t + C := by
      rw [integral_add (hk.const_mul K) (hklog.const_mul C), integral_const_mul,
        integral_const_mul, hkval]
      rw [show (∫ x in Ioi (1 : ℝ), k x * Real.log x) = t⁻¹ ^ 2 from (log_kernel t ht).2]
      field_simp

private theorem residue_limit {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hz : riemannZeta ρ = 0)
    (hd : deriv riemannZeta ρ ≠ 0)
    (hg : ∀ d : ℝ, 0 < d → partialSum (moebiusTwist ρ) =O[atTop] fun x ↦ x ^ d) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) * transform (moebiusTwist ρ) t)
      (𝓝[>] 0) (𝓝 ((deriv riemannZeta ρ)⁻¹)) := by
  have hρ' : ρ ≠ 1 := by intro h; rw [h, one_re] at hρ; norm_num at hρ
  have hcast : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_zero] using
        (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
      exact ofReal_ne_zero.mpr (ne_of_gt ht)
  have hder := (differentiableAt_riemannZeta hρ').hasDerivAt.tendsto_slope_zero.comp hcast
  apply (hder.inv₀ hd).congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    (show ∀ᶠ t : ℝ in 𝓝 0, t < 1 / 2 from Iio_mem_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds] with t ht hu
  have htpos : 0 < t := ht
  have hp : ρ + (t : ℂ) ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    simp [hρ] at hr
    linarith
  have hh := transform_moebius hρ hg (s := (t : ℂ)) (by simpa) hp
  have hn : riemannZeta (ρ + t) ≠ 0 := by
    intro h
    simp [h] at hh
  have hh' : transform (moebiusTwist ρ) t = (riemannZeta (ρ + t))⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [hh, mul_inv_cancel₀ hn]
  simp [hz, smul_eq_mul, hh', mul_comm]

private theorem growth_of_bound {a : ℕ → ℂ} {L : ℂ} {K C : ℝ}
    (h : ∀ x : ℝ, 1 < x →
      ‖partialSum a x - L * (Real.log x : ℂ)‖ ≤ K + C * Real.log x) :
    ∀ d : ℝ, 0 < d → partialSum a =O[atTop] fun x ↦ x ^ d := by
  apply log_growth (K := K) (C := C + ‖L‖)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  calc
    ‖partialSum a x‖ =
        ‖(partialSum a x - L * (Real.log x : ℂ)) + L * (Real.log x : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖partialSum a x - L * (Real.log x : ℂ)‖ + ‖L * (Real.log x : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.log_nonneg hx.le), add_mul, ← add_assoc]
      exact add_le_add_left (h x hx) _

private theorem residue_bound {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hz : riemannZeta ρ = 0)
    (hd : deriv riemannZeta ρ ≠ 0) {L : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop,
      ‖partialSum (moebiusTwist ρ) (n : ℝ) - L * (Real.log n : ℂ)‖ ≤ C * Real.log n) :
    ‖(deriv riemannZeta ρ)⁻¹ - L‖ ≤ C := by
  obtain ⟨K, _, hK⟩ := partialSum_bound hC h
  have hg := growth_of_bound hK
  have hlim := ((residue_limit hρ hz hd hg).sub_const L).norm
  have hlim' : Tendsto (fun t : ℝ ↦ K * t + C) (𝓝[>] 0) (𝓝 C) := by
    simpa using
      (show ContinuousAt (fun t : ℝ ↦ K * t + C) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  exact transform_bound hK hg ht

-- The functional equation reflects every zero on the left except the negative even integers.
private theorem rh_of_nonvanishing
    (hn : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → riemannZeta z ≠ 0) : RiemannHypothesis := by
  intro z hz htr hz1
  rcases lt_trichotomy z.re (1 / 2) with hlt | he | hgt
  · exfalso
    let w : ℂ := 1 - z
    have hw : 1 / 2 < w.re := by simp [w]; linarith
    have hw1 : w ≠ 1 := by
      intro hw'
      have hz0 : z = 0 := by dsimp [w] at hw'; linear_combination -hw'
      rw [hz0, riemannZeta_zero] at hz
      norm_num at hz
    have hwN (n : ℕ) : w ≠ -(n : ℂ) := by
      intro heq
      have hh := congrArg Complex.re heq
      simp at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hf := riemannZeta_one_sub hwN hw1
    have hwz : 1 - w = z := by dsimp [w]; ring
    rw [hwz, hz] at hf
    have hcos : Complex.cos (↑Real.pi * w / 2) = 0 := by
      have hbase : (2 * (↑Real.pi : ℂ)) ^ (-w) ≠ 0 :=
        cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      have hp : 2 * (2 * (↑Real.pi : ℂ)) ^ (-w) * Gamma w ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hbase) (Gamma_ne_zero_of_re_pos (by linarith))
      exact ((mul_eq_zero.mp hf.symm).resolve_right (hn w hw hw1) |> mul_eq_zero.mp).resolve_left hp
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hwk : w = 2 * (k : ℂ) + 1 := by
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
      linear_combination 2 * hk
    have hzk : z = -2 * (k : ℂ) := by dsimp [w] at hwk; linear_combination -hwk
    have hkpos : 0 < k := by
      have hh := congrArg Complex.re hwk
      norm_num [mul_re] at hh
      have : (-1 : ℝ) < k := by linarith
      have hi : (-1 : ℤ) < k := by exact_mod_cast this
      have hk0 : 0 ≤ k := by omega
      by_contra! h
      have hkz : k = 0 := le_antisymm h hk0
      subst k
      simp at hwk
      exact hw1 hwk
    obtain ⟨n, hn'⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := by
      refine ⟨(k - 1).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    apply htr
    refine ⟨n, ?_⟩
    simpa [hn'] using hzk
  · exact he
  · exact (hn z hgt hz1 hz).elim

open OMA.S_mo_487088

private theorem partialSum_twist_nat (ρ : ℂ) (n : ℕ) :
    partialSum (moebiusTwist ρ) (n : ℝ) = twistedSum ρ n := by
  simp [partialSum, moebiusTwist, twistedSum]

end

end OMA.Mo487088

open OMA.Mo487088 OMA.S_mo_487088 in
theorem OMA.solution : type_of% @OMA.S_mo_487088.main := by
  intro ρ hρ hz hd
  refine ⟨?_, ?_, ?_⟩
  · intro C hC hlt N
    by_contra! h
    have hb : ∀ᶠ n : ℕ in atTop,
        ‖partialSum (moebiusTwist ρ) (n : ℝ) - (0 : ℂ) * (Real.log n : ℂ)‖ ≤
          C * Real.log n := by
      filter_upwards [eventually_ge_atTop (max N 2)] with n hn
      simpa [partialSum_twist_nat] using h n (le_trans (le_max_left _ _) hn)
        (lt_of_lt_of_le (by decide : 1 < 2) (le_trans (le_max_right _ _) hn))
    have hh := residue_bound hρ hz hd hC hb
    simp only [sub_zero] at hh
    exact (not_le_of_gt hlt) hh
  · rintro ⟨C, hC, h⟩
    have hb : ∀ᶠ n : ℕ in atTop,
        ‖partialSum (moebiusTwist ρ) (n : ℝ) - (0 : ℂ) * (Real.log n : ℂ)‖ ≤
          C * Real.log n := by simpa [partialSum_twist_nat] using h
    obtain ⟨K, _, hK⟩ := partialSum_bound hC hb
    apply rh_of_nonvanishing
    intro z hzr hz1 hzz
    have hs : 0 < (z - ρ).re := by rw [sub_re, hρ]; linarith
    have hh := transform_moebius hρ (growth_of_bound hK) hs
      (show ρ + (z - ρ) ≠ 1 by rwa [add_sub_cancel])
    rw [add_sub_cancel, hzz, zero_mul] at hh
    exact zero_ne_one hh
  · intro L hL
    have hlim (ε : ℝ) (hε : 0 < ε) : ‖(deriv riemannZeta ρ)⁻¹ - L‖ ≤ ε := by
      apply residue_bound hρ hz hd hε.le
      filter_upwards [eventually_ge_atTop (2 : ℕ), Metric.tendsto_nhds.mp hL ε hε] with n hn he
      have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hp := Real.log_pos hn'
      have hp' : (Real.log n : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
      rw [dist_eq_norm, div_sub' hp', mul_comm (Real.log n : ℂ) L] at he
      rw [norm_div, norm_real, Real.norm_of_nonneg hp.le, div_lt_iff₀ hp] at he
      simpa [partialSum_twist_nat] using he.le
    have hzero : ‖(deriv riemannZeta ρ)⁻¹ - L‖ ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε ↦ by simpa using hlim ε hε
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))).symm
