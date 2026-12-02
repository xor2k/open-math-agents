import OMAStatements.S_mo_314144

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology Real Interval NNReal

noncomputable section

namespace Mo314144

private def eulerTerm (n : ℕ) (s : ℂ) : ℂ :=
  let a : ℝ := (n : ℝ) + 1
  (a : ℂ) ^ (-s) + dslope (fun w : ℂ ↦ ((a + 1 : ℝ) : ℂ) ^ (1 - w) -
    (a : ℂ) ^ (1 - w)) 1 s

private theorem differentiable_shift_cpow {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun w : ℂ ↦ (a : ℂ) ^ (1 - w)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp_rw [Complex.cpow_def_of_ne_zero ha']
  fun_prop

private theorem differentiable_eulerTerm (n : ℕ) :
    Differentiable ℂ (eulerTerm n) := by
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha' : ((↑((n : ℝ) + 1) : ℂ)) ≠ 0 := by exact_mod_cast ha.ne'
  unfold eulerTerm
  dsimp only
  apply Differentiable.add
  · simp_rw [Complex.cpow_def_of_ne_zero ha']
    fun_prop
  · rw [← differentiableOn_univ]
    apply (Complex.differentiableOn_dslope (by simp)).2
    exact ((differentiable_shift_cpow (by positivity)).sub
      (differentiable_shift_cpow ha)).differentiableOn

private theorem integral_cpow_at_one {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in a..a + 1, (x : ℂ) ^ (-(1 : ℂ))) =
      ((Real.log (a + 1) - Real.log a : ℝ) : ℂ) := by
  calc
    _ = ∫ x : ℝ in a..a + 1, (↑(x⁻¹ : ℝ) : ℂ) := by
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [cpow_neg_one, ofReal_inv]
    _ = _ := by
      rw [intervalIntegral.integral_ofReal]
      congr 1
      rw [integral_inv]
      · rw [Real.log_div (by positivity) ha.ne']
      · rw [uIcc_of_le (by linarith)]
        exact fun h ↦ ha.not_ge h.1

private theorem deriv_shift_cpow_one {a : ℝ} (ha : 0 < a) :
    deriv (fun w : ℂ ↦ (a : ℂ) ^ (1 - w)) 1 = -(Real.log a : ℂ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp_rw [Complex.cpow_def_of_ne_zero ha']
  have h := ((((hasDerivAt_id (1 : ℂ)).const_sub 1).const_mul (Complex.log (a : ℂ))).cexp)
  simpa [Complex.ofReal_log ha.le] using h.deriv

private theorem eulerTerm_eq (n : ℕ) (s : ℂ) :
    eulerTerm n s = (↑((n : ℝ) + 1) : ℂ) ^ (-s) -
      ∫ x : ℝ in (n : ℝ) + 1..(n : ℝ) + 1 + 1, (x : ℂ) ^ (-s) := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  change (a : ℂ) ^ (-s) + dslope (fun w : ℂ ↦ ((a + 1 : ℝ) : ℂ) ^ (1 - w) -
    (a : ℂ) ^ (1 - w)) 1 s = (a : ℂ) ^ (-s) - ∫ x : ℝ in a..a + 1, (x : ℂ) ^ (-s)
  by_cases hs : s = 1
  · subst s
    rw [dslope_same]
    have h := deriv_sub ((differentiable_shift_cpow (show 0 < a + 1 by linarith)).differentiableAt
        (x := (1 : ℂ))) ((differentiable_shift_cpow ha).differentiableAt)
    change deriv (fun w : ℂ ↦ ((a + 1 : ℝ) : ℂ) ^ (1 - w) - (a : ℂ) ^ (1 - w)) 1 = _ at h
    rw [h, deriv_shift_cpow_one (show 0 < a + 1 by linarith),
      deriv_shift_cpow_one ha, integral_cpow_at_one ha]
    push_cast
    ring
  · rw [dslope_of_ne _ hs, slope_def_field,
      integral_cpow (Or.inr ⟨by simpa using hs, ?_⟩)]
    · simp only [sub_self, cpow_zero, sub_zero, neg_add_eq_sub]
      rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]
      ring
    · rw [uIcc_of_le (by linarith : a ≤ a + 1)]
      exact fun h ↦ ha.not_ge h.1

private theorem norm_eulerTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖eulerTerm n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) ∧
    ‖eulerTerm n s‖ ≤ 2 * ((n : ℝ) + 1) ^ (-s.re) := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hs₀ : -s ≠ 0 := neg_ne_zero.mpr (fun he ↦ by simp [he] at hs)
  have hc : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-s)) [[a, a + 1]] :=
    continuous_ofReal.continuousOn.cpow_const fun x hx ↦
      Complex.ofReal_mem_slitPlane.mpr (ha.trans_le ((uIcc_of_le (by linarith : a ≤ a + 1) ▸ hx).1))
  have heq : eulerTerm n s = ∫ x : ℝ in a..a + 1, (a : ℂ) ^ (-s) - (x : ℂ) ^ (-s) := by
    rw [eulerTerm_eq, intervalIntegral.integral_sub intervalIntegrable_const hc.intervalIntegrable,
      intervalIntegral.integral_const]
    simp [a]
  rw [heq]
  constructor
  · have hMVT (x : ℝ) (hx : x ∈ Icc a (a + 1)) :
        ‖(a : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
      rw [norm_sub_rev]
      refine (norm_image_sub_le_of_norm_deriv_le_segment'
        (f' := fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) (a := a) (b := a + 1)
        (C := ‖s‖ * a ^ (-s.re - 1))
        (fun t ht ↦ (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' hs₀).hasDerivWithinAt)
        (fun t ht ↦ ?_) x hx).trans ?_
      · rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (ha.trans_le ht.1)]
        simp only [sub_re, neg_re, one_re]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)) (norm_nonneg _)
      · exact mul_le_of_le_one_right (by positivity) (by linarith [hx.2])
    simpa [uIcc_of_le (by linarith : a ≤ a + 1)] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := a + 1)
        (f := fun x ↦ (a : ℂ) ^ (-s) - (x : ℂ) ^ (-s))
        (C := ‖s‖ * a ^ (-s.re - 1))
        (fun x hx ↦ hMVT x (uIoc_subset_uIcc hx |> (uIcc_of_le (by linarith : a ≤ a + 1) ▸ ·))))
  · suffices ∀ x ∈ [[a, a + 1]], ‖(a : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤
        2 * a ^ (-s.re) by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx ↦ this x (uIoc_subset_uIcc hx))
    intro x hx
    rw [uIcc_of_le (by linarith : a ≤ a + 1)] at hx
    refine (norm_sub_le _ _).trans ?_
    rw [norm_cpow_eq_rpow_re_of_pos ha, norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1),
      neg_re, two_mul]
    exact add_le_add_right (Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr hs.le)) _

private theorem summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ p) 1).2
      (Real.summable_nat_rpow.mpr hp)

private theorem summable_eulerTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n ↦ ‖eulerTerm n s‖) :=
  ((summable_shift_rpow (p := -s.re - 1) (by linarith)).mul_left ‖s‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ (norm_eulerTerm_le n hs).1)

private theorem eulerSeries_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' n, eulerTerm n s) = riemannZeta₀ s := by
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hp : (-s).re < -1 := by simpa using hs
  have hz : (∑' n : ℕ, (↑((n : ℝ) + 1) : ℂ) ^ (-s)) = riemannZeta s := by
    simpa only [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  have hsum : Summable (fun n : ℕ ↦ (↑((n : ℝ) + 1) : ℂ) ^ (-s)) := by
    simpa only [one_div, Complex.cpow_neg, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s) 1).2
        (summable_one_div_nat_cpow.mpr hs)
  have hI : Tendsto (fun N : ℕ ↦ ∫ x : ℝ in 1..(N : ℝ) + 1, (x : ℂ) ^ (-s))
      atTop (𝓝 ((s - 1)⁻¹)) := by
    have h := intervalIntegral_tendsto_integral_Ioi 1
      ((integrableOn_Ioi_cpow_iff (by norm_num : (0 : ℝ) < 1)).mpr hp)
      (show Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop from
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [integral_Ioi_cpow_of_lt hp (by norm_num : (0 : ℝ) < 1)] at h
    convert h using 2
    simp only [Complex.ofReal_one, Complex.one_cpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, one_div]
  have h := ((hz ▸ hsum.tendsto_sum_tsum_nat).sub hI)
  have hζ₀ : riemannZeta₀ s = riemannZeta s - (s - 1)⁻¹ := by simp [riemannZeta₀, hs₁]
  rw [← hζ₀] at h
  refine tendsto_nhds_unique (summable_eulerTerm (by linarith : 0 < s.re)).of_norm.tendsto_sum_tsum_nat ?_
  apply h.congr
  intro N
  simp only [eulerTerm_eq, Finset.sum_sub_distrib]
  congr 1
  symm
  simpa only [Nat.cast_zero, zero_add, Nat.cast_succ, add_assoc] using
    (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun n : ℕ ↦ (n : ℝ) + 1) (n := N)
      (f := fun x : ℝ ↦ (x : ℂ) ^ (-s)) fun k _ ↦ by
        apply ContinuousOn.intervalIntegrable
        apply continuous_ofReal.continuousOn.cpow_const
        intro x hx
        rw [uIcc_of_le (by push_cast; linarith)] at hx
        exact Complex.ofReal_mem_slitPlane.mpr (lt_of_lt_of_le (by positivity) hx.1))

private theorem eulerSeries_differentiable :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' n, eulerTerm n s) {s | 0 < s.re} := by
  intro s hs
  change 0 < s.re at hs
  let U : Set ℂ := {z | s.re / 2 < z.re} ∩ {z | ‖z‖ < ‖s‖ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n, eulerTerm n z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_shift_rpow (p := -(s.re / 2) - 1) (by linarith)).mul_left (‖s‖ + 1))
      (fun n ↦ (differentiable_eulerTerm n).differentiableOn) hU ?_
    intro n z hz
    obtain ⟨hzre, hzn⟩ := hz
    change s.re / 2 < z.re at hzre
    change ‖z‖ < ‖s‖ + 1 at hzn
    refine (norm_eulerTerm_le n (by linarith : 0 < z.re)).1.trans
      (mul_le_mul hzn.le ?_ (by positivity) (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      (by linarith)
  exact (hd.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

private theorem riemannZeta₀_eq_eulerSeries {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = ∑' n, eulerTerm n s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear 0
  have hEq : riemannZeta₀ =ᶠ[𝓝 (2 : ℂ)] (fun z ↦ ∑' n, eulerTerm n z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact (eulerSeries_eq hz).symm
  have ha : AnalyticOnNhd ℂ riemannZeta₀ U :=
    fun z _ ↦ differentiable_riemannZeta₀.analyticAt z
  exact ha.eqOn_of_preconnected_of_eventuallyEq
    (eulerSeries_differentiable.analyticOnNhd hU) hc.isPreconnected
    (show (2 : ℂ) ∈ U by norm_num [U]) hEq hs

private theorem norm_eulerTerm_three_quarters (n : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖eulerTerm n s‖ ≤ 2 * (1 + ‖s‖) ^ (3 / 4 : ℝ) * ((n : ℝ) + 1) ^ (-5 / 4 : ℝ) := by
  let a : ℝ := (n : ℝ) + 1
  let R : ℝ := 1 + ‖s‖
  have ha : 1 ≤ a := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hR : 0 < R := by dsimp [R]; positivity
  have h := norm_eulerTerm_le n (by linarith : 0 < s.re)
  change ‖eulerTerm n s‖ ≤ 2 * R ^ (3 / 4 : ℝ) * a ^ (-5 / 4 : ℝ)
  by_cases hAR : a ≤ R
  · calc
      _ ≤ 2 * a ^ (-s.re) := h.2
      _ ≤ 2 * a ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha (by linarith)) (by norm_num)
      _ = 2 * a ^ (3 / 4 : ℝ) * a ^ (-5 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add ha₀]
        norm_num
      _ ≤ _ := by gcongr
  · have hRA : R ≤ a := le_of_not_ge hAR
    have hsplit : R = R ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hR]
      norm_num
    calc
      _ ≤ ‖s‖ * a ^ (-s.re - 1) := h.1
      _ ≤ R * a ^ (-3 / 2 : ℝ) :=
        mul_le_mul (by dsimp [R]; linarith) (Real.rpow_le_rpow_of_exponent_le ha (by linarith))
          (by positivity) hR.le
      _ = R ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) * a ^ (-3 / 2 : ℝ) := by
        conv_lhs => rw [hsplit]
      _ ≤ R ^ (3 / 4 : ℝ) * a ^ (1 / 4 : ℝ) * a ^ (-3 / 2 : ℝ) := by gcongr
      _ = R ^ (3 / 4 : ℝ) * a ^ (-5 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add ha₀]
        norm_num
      _ ≤ _ := by
        gcongr
        linarith [Real.rpow_nonneg hR.le (3 / 4 : ℝ)]

/-- Two termwise estimates for Euler summation give sublinear growth on the closed half-plane. -/
private theorem riemannZeta₀_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖riemannZeta₀ s‖ ≤ C * (1 + ‖s‖) ^ (3 / 4 : ℝ) := by
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-5 / 4 : ℝ)
  have hu : Summable u := summable_shift_rpow (by norm_num)
  refine ⟨2 * ∑' n, u n, by positivity, ?_⟩
  intro s hs
  have hsum := summable_eulerTerm (by linarith : 0 < s.re)
  rw [riemannZeta₀_eq_eulerSeries (by linarith : 0 < s.re)]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  calc
    _ ≤ ∑' n, (2 * (1 + ‖s‖) ^ (3 / 4 : ℝ)) * u n :=
      hsum.tsum_le_tsum (fun n ↦ norm_eulerTerm_three_quarters n hs) (hu.mul_left _)
    _ = _ := by rw [tsum_mul_left]; ring

/-- A holomorphic function with integrable power decay has zero integral on the imaginary axis. -/
private theorem integral_vertical_eq_zero {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {z | 0 ≤ z.re}) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 < R)
    (hbound : ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖g z‖ ≤ D * ‖z‖ ^ (-5 / 4 : ℝ)) :
    Integrable (fun t : ℝ ↦ g ((t : ℂ) * I)) ∧ (∫ t : ℝ, g ((t : ℂ) * I)) = 0 := by
  have hre (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have him (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  have hline (ε : ℝ) (hε : |ε| = 1) :
      IntegrableOn (fun t : ℝ ↦ g ((↑(ε * t) : ℂ) * I)) (Ici 0) := by
    have hc : Continuous (fun t : ℝ ↦ g ((↑(ε * t) : ℂ) * I)) :=
      hg.continuousOn.comp_continuous (by fun_prop) (fun t ↦ by simp)
    refine (hc.continuousOn.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
      (Asymptotics.isBigO_iff.mpr ⟨D, ?_⟩)
      (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num : (-5 / 4 : ℝ) < -1))
    filter_upwards [eventually_ge_atTop R] with t ht
    have ht₀ := hR.le.trans ht
    have hnorm : ‖(↑(ε * t) : ℂ) * I‖ = t := by
      simp [Real.norm_eq_abs, hε, abs_of_nonneg ht₀]
    have ht' : R ≤ ‖(↑(ε * t) : ℂ) * I‖ := by rw [hnorm]; exact ht
    have hb := hbound ((↑(ε * t) : ℂ) * I) (by simp) ht'
    rw [hnorm] at hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht₀ _)] using hb
  have hint : Integrable (fun t : ℝ ↦ g ((t : ℂ) * I)) := by
    rw [← integrableOn_univ, ← Iic_union_Ici_of_le (le_refl (0 : ℝ)), integrableOn_union]
    refine ⟨?_, by simpa using hline 1 (by norm_num)⟩
    simpa using (hline (-1) (by norm_num)).comp_neg
  refine ⟨hint, ?_⟩
  have hsmall {l u : ℝ → ℝ} {e : ℝ → ℝ → ℂ}
      (hlen : ∀ᶠ T in atTop, |u T - l T| ≤ 2 * T)
      (hgeom : ∀ᶠ T in atTop, ∀ x ∈ uIoc (l T) (u T), 0 ≤ (e T x).re ∧ T ≤ ‖e T x‖) :
      Tendsto (fun T ↦ ∫ x in l T..u T, g (e T x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun T : ℝ ↦ (2 * D) * T ^ (-1 / 4 : ℝ))
    · filter_upwards [hlen, hgeom, eventually_ge_atTop R] with T hTlen hTgeom hTR
      have hT := hR.trans_le hTR
      calc
        _ ≤ D * T ^ (-5 / 4 : ℝ) * |u T - l T| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          obtain ⟨hxr, hxT⟩ := hTgeom x hx
          exact (hbound _ hxr (hTR.trans hxT)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hT hxT (by norm_num)) hD)
        _ ≤ D * T ^ (-5 / 4 : ℝ) * (2 * T) :=
          mul_le_mul_of_nonneg_left hTlen (by positivity)
        _ = (2 * D) * (T ^ (-5 / 4 : ℝ) * T ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hT]; norm_num
    · simpa [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).const_mul (2 * D)
  have hhorizontal (ε : ℝ) (hε : |ε| = 1) :
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in 0..T, g ((x : ℂ) + (↑(ε * T) : ℂ) * I))
        atTop (𝓝 0) := by
    apply hsmall
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [sub_zero, abs_of_nonneg hT]
      linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT x hx
      rw [uIoc_of_le hT] at hx
      refine ⟨by rw [hre]; exact hx.1.le, ?_⟩
      simpa [him, abs_mul, hε, abs_of_nonneg hT] using
        (abs_im_le_norm ((x : ℂ) + (↑(ε * T) : ℂ) * I))
  have hright : Tendsto (fun T : ℝ ↦ ∫ y : ℝ in -T..T, g ((T : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
    apply hsmall
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
      linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT y _
      refine ⟨by rwa [hre], ?_⟩
      simpa [hre, abs_of_nonneg hT] using abs_re_le_norm ((T : ℂ) + (y : ℂ) * I)
  have hleft := (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have hthree : Tendsto (fun T : ℝ ↦
      (∫ x : ℝ in 0..T, g ((x : ℂ) + (↑(-T) : ℂ) * I)) -
      (∫ x : ℝ in 0..T, g ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ y : ℝ in -T..T, g ((T : ℂ) + (y : ℂ) * I))) atTop (𝓝 0) := by
    simpa using ((hhorizontal (-1) (by norm_num)).sub (hhorizontal 1 (by norm_num))).add
      (hright.const_mul I)
  have hbetween : ∀ᶠ T : ℝ in atTop,
      (∫ x : ℝ in 0..T, g ((x : ℂ) + (↑(-T) : ℂ) * I)) -
      (∫ x : ℝ in 0..T, g ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ y : ℝ in -T..T, g ((T : ℂ) + (y : ℂ) * I)) =
      I * (∫ y : ℝ in -T..T, g ((y : ℂ) * I)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((↑(-T) : ℂ) * I) ((T : ℂ) + (T : ℂ) * I) (hg.mono ?_)
    · apply sub_eq_zero.mp
      simpa [hre, him, smul_eq_mul] using h
    · intro z hz
      have hr : z.re ∈ [[0, T]] := by simpa [hre] using (mem_reProdIm.mp hz).1
      rw [uIcc_of_le hT] at hr
      exact hr.1
  exact (mul_eq_zero.mp (tendsto_nhds_unique hleft (hthree.congr' hbetween))).resolve_left I_ne_zero

private theorem integral_cauchyKernel {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ, ((↑(t ^ 2 + r ^ 2) : ℂ))⁻¹) = (↑(Real.pi / r) : ℂ) := by
  let γ : ℝ≥0 := ⟨r, hr.le⟩
  have hγ : γ ≠ 0 := by
    intro h
    exact hr.ne' (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h)
  have heq (t : ℝ) : (t ^ 2 + r ^ 2)⁻¹ =
      (Real.pi / r) * ProbabilityTheory.cauchyPDFReal 0 γ t := by
    rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero]
    change _ = (Real.pi / r) * (Real.pi⁻¹ * r * (t ^ 2 + r ^ 2)⁻¹)
    field_simp [Real.pi_ne_zero, hr.ne']
  simp_rw [← ofReal_inv, heq]
  calc
    _ = (↑(∫ t : ℝ, Real.pi / r * ProbabilityTheory.cauchyPDFReal 0 γ t) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    _ = _ := by
      rw [integral_const_mul, ProbabilityTheory.integral_cauchyPDFReal_eq_one _ hγ, mul_one]

/-- The Cauchy kernel reproduces holomorphic functions of sublinear growth on the half-plane. -/
private theorem cauchy_average {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 ≤ z.re}) {r : ℝ} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, 0 ≤ z.re → 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ (3 / 4 : ℝ)) :
    Integrable (fun t : ℝ ↦ f ((t : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ)) ∧
    (∫ t : ℝ, f ((t : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ)) =
      (↑(Real.pi / r) : ℂ) * f (r : ℂ) := by
  let g : ℂ → ℂ := fun z ↦ dslope f (r : ℂ) z / (z + (r : ℂ))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hnhds : {z : ℂ | 0 ≤ z.re} ∈ 𝓝 (r : ℂ) :=
    mem_of_superset (hopen.mem_nhds (show (r : ℂ) ∈ {z : ℂ | 0 < z.re} by simpa))
      (fun z hz ↦ show 0 ≤ z.re from le_of_lt (show 0 < z.re from hz))
  have hg : DifferentiableOn ℂ g {z | 0 ≤ z.re} := by
    refine ((Complex.differentiableOn_dslope hnhds).2 hf).div
      (differentiableOn_id.add_const _) ?_
    intro z hz h
    change 0 ≤ z.re at hz
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hgf (z : ℂ) (hz : z ≠ (r : ℂ)) :
      g z = (f z - f (r : ℂ)) / ((z - (r : ℂ)) * (z + (r : ℂ))) := by
    change dslope f (r : ℂ) z / (z + (r : ℂ)) = _
    rw [dslope_of_ne _ hz, slope_def_field, div_div]
  let R : ℝ := max 1 (2 * r)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hdecay (z : ℂ) (hzre : 0 ≤ z.re) (hz : R ≤ ‖z‖) :
      ‖g z‖ ≤ (4 * (C + ‖f (r : ℂ)‖)) * ‖z‖ ^ (-5 / 4 : ℝ) := by
    have hx : 0 < ‖z‖ := hR.trans_le hz
    have hx₁ : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hxr : 2 * r ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hz' : z ≠ (r : ℂ) := by
      intro h
      rw [h, Complex.norm_of_nonneg hr.le] at hxr
      linarith
    have hm : ‖z‖ / 2 ≤ ‖z - (r : ℂ)‖ := by
      have hh := norm_add_le (z - (r : ℂ)) (r : ℂ)
      rw [sub_add_cancel, Complex.norm_of_nonneg hr.le] at hh
      linarith
    have hp : ‖z‖ / 2 ≤ ‖z + (r : ℂ)‖ := by
      have hh := norm_sub_le (z + (r : ℂ)) (r : ℂ)
      rw [add_sub_cancel_right, Complex.norm_of_nonneg hr.le] at hh
      linarith
    have hpow : 1 ≤ ‖z‖ ^ (3 / 4 : ℝ) := Real.one_le_rpow hx₁ (by norm_num)
    have hnum : ‖f z - f (r : ℂ)‖ ≤ (C + ‖f (r : ℂ)‖) * ‖z‖ ^ (3 / 4 : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (hbound z hzre hx₁)
        (le_mul_of_one_le_right (norm_nonneg _) hpow)
    rw [hgf z hz', norm_div, norm_mul]
    calc
      _ ≤ ((C + ‖f (r : ℂ)‖) * ‖z‖ ^ (3 / 4 : ℝ)) / (‖z‖ / 2 * (‖z‖ / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul hm hp (by positivity) (norm_nonneg _))
      _ = _ := by
        rw [show (-5 / 4 : ℝ) = 3 / 4 - (2 : ℕ) by norm_num,
          Real.rpow_sub_natCast hx.ne']
        ring
  obtain ⟨hgi, hgz⟩ := integral_vertical_eq_zero hg (by positivity) hR hdecay
  have hk : Integrable (fun t : ℝ ↦ ((↑(t ^ 2 + r ^ 2) : ℂ))⁻¹) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_cauchyKernel hr, ofReal_ne_zero]
    exact div_ne_zero Real.pi_ne_zero hr.ne'
  have heq (t : ℝ) : f ((t : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ) =
      f (r : ℂ) * ((↑(t ^ 2 + r ^ 2) : ℂ))⁻¹ - g ((t : ℂ) * I) := by
    have hne : (t : ℂ) * I ≠ (r : ℂ) := by
      intro h
      have h' := congrArg Complex.re h
      simp at h'
      linarith
    have hprod : ((t : ℂ) * I - (r : ℂ)) * ((t : ℂ) * I + (r : ℂ)) =
        -(↑(t ^ 2 + r ^ 2) : ℂ) := by
      push_cast
      linear_combination ((t : ℂ) ^ 2) * Complex.I_sq
    rw [hgf _ hne, hprod, div_neg]
    ring
  have hki := hk.const_mul (f (r : ℂ))
  refine ⟨(hki.sub hgi).congr (Eventually.of_forall fun t ↦ (heq t).symm), ?_⟩
  calc
    _ = ∫ t : ℝ, f (r : ℂ) * ((↑(t ^ 2 + r ^ 2) : ℂ))⁻¹ - g ((t : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = _ := by
      rw [integral_sub hki hgi, hgz, sub_zero, integral_const_mul, integral_cauchyKernel hr, mul_comm]

private theorem centered_zeta_integral (a : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ, riemannZeta (1 / 2 + (↑(t + a) : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ)) =
    (↑(Real.pi / r) : ℂ) *
      (riemannZeta₀ (1 / 2 + (r : ℂ) + (a : ℂ) * I) -
        (1 / 2 + (r : ℂ) - (a : ℂ) * I)⁻¹) := by
  let c : ℂ := 1 / 2 + (a : ℂ) * I
  let d : ℂ := 1 / 2 - (a : ℂ) * I
  let f : ℂ → ℂ := fun z ↦ riemannZeta₀ (z + c)
  let p : ℂ → ℂ := fun z ↦ (z + d)⁻¹
  have hc : c.re = 1 / 2 := by norm_num [c]
  have hd : d.re = 1 / 2 := by norm_num [d]
  obtain ⟨C, hC, hζ⟩ := riemannZeta₀_growth
  have hfd : Differentiable ℂ f :=
    differentiable_riemannZeta₀.comp (differentiable_id.add_const c)
  have hfgrowth (z : ℂ) (hz : 0 ≤ z.re) (hn : 1 ≤ ‖z‖) :
      ‖f z‖ ≤ (C * (2 + ‖c‖) ^ (3 / 4 : ℝ)) * ‖z‖ ^ (3 / 4 : ℝ) := by
    have hzc : 1 / 2 ≤ (z + c).re := by simp [hc, hz]
    have hnorm : 1 + ‖z + c‖ ≤ (2 + ‖c‖) * ‖z‖ := by
      have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ 1 + ‖c‖ by positivity)
      linarith [norm_add_le z c]
    change ‖riemannZeta₀ (z + c)‖ ≤ _
    refine (hζ _ hzc).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg z)]
    gcongr
  have hpd : DifferentiableOn ℂ p {z | 0 ≤ z.re} := by
    apply (differentiableOn_id.add_const d).inv
    intro z hz h
    change 0 ≤ z.re at hz
    have he := congrArg Complex.re h
    simp [hd] at he
    linarith
  have hpgrowth (z : ℂ) (hz : 0 ≤ z.re) (hn : 1 ≤ ‖z‖) :
      ‖p z‖ ≤ 2 * ‖z‖ ^ (3 / 4 : ℝ) := by
    have h : 1 / 2 ≤ ‖z + d‖ := by
      calc
        _ ≤ (z + d).re := by simp [hd, hz]
        _ ≤ |(z + d).re| := le_abs_self _
        _ ≤ ‖z + d‖ := abs_re_le_norm _
    change ‖(z + d)⁻¹‖ ≤ _
    rw [norm_inv]
    calc
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
      _ ≤ _ := le_mul_of_one_le_right (by norm_num)
        (Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 3 / 4))
  obtain ⟨hfi, hf⟩ := cauchy_average hfd.differentiableOn hr (by positivity) hfgrowth
  obtain ⟨hpi, hp⟩ := cauchy_average hpd hr (by norm_num) hpgrowth
  let P : ℝ → ℂ := fun t ↦ p ((t : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ)
  have heq (t : ℝ) :
      riemannZeta (1 / 2 + (↑(t + a) : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ) =
        f ((t : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ) - P (-t) := by
    let s : ℂ := 1 / 2 + (↑(t + a) : ℂ) * I
    have hs : s ≠ 1 := by
      intro h
      have he := congrArg Complex.re h
      norm_num [s] at he
    change riemannZeta s / _ = _ - _
    have hshift : s = (t : ℂ) * I + c := by dsimp [s, c]; push_cast; ring
    have hreflect : s - 1 = -((↑(-t) : ℂ) * I + d) := by
      dsimp [s, d]
      push_cast
      ring
    rw [riemannZeta_eq_inv_sub_add hs, hreflect, ← neg_inv, hshift]
    simp only [P, p, f, neg_sq]
    ring
  calc
    _ = ∫ t : ℝ, f ((t : ℂ) * I) / (↑(t ^ 2 + r ^ 2) : ℂ) - P (-t) :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = (↑(Real.pi / r) : ℂ) * (f (r : ℂ) - p (r : ℂ)) := by
      rw [integral_sub hfi (show Integrable (fun t ↦ P (-t)) from hpi.comp_neg),
        integral_neg_eq_self P volume, hf, show (∫ t, P t) = _ from hp, mul_sub]
    _ = _ := by
      simp only [f, p, c, d]
      rw [show (r : ℂ) + (1 / 2 + (a : ℂ) * I) =
          1 / 2 + (r : ℂ) + (a : ℂ) * I by ring,
        show (r : ℂ) + (1 / 2 - (a : ℂ) * I) =
          1 / 2 + (r : ℂ) - (a : ℂ) * I by ring]

end Mo314144

theorem OMA.solution : type_of% @OMA.S_mo_314144.main := by
  intro a b hb
  let F : ℝ → ℂ := fun t ↦ riemannZeta (1 / 2 + (↑(t + a) : ℂ) * I) /
    (↑(t ^ 2 + |b| ^ 2) : ℂ)
  calc
    _ = ∫ t : ℝ, F (t - a) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t ↦ by simp [F, sq_abs]
    _ = ∫ t : ℝ, F t := integral_sub_right_eq_self F a
    _ = _ := Mo314144.centered_zeta_integral a (abs_pos.mpr hb)
