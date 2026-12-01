import OMAStatements.S_mo_192124

/-!
The symmetric summand comes from trapezoid errors over intervals of width two.
The Hasse summand is a Mellin transform of a binomial kernel, and the logarithmic
series sums these kernels.
-/

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped Interval
open OMA.S_mo_192124

namespace OMA.Mo192124

private lemma continue_halfPlane {f g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re})
    (hg : DifferentiableOn ℂ g {z : ℂ | a < z.re})
    (he : ∀ z : ℂ, b < z.re → f z = g z) :
    ∀ z : ℂ, a < z.re → f z = g z := by
  have ho : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hb : b < (((b + 1 : ℝ) : ℂ)).re := by simp
  have hn : f =ᶠ[𝓝 ((b + 1 : ℝ) : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb] with z hz
    exact he z hz
  exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd ho)
    (convex_halfSpace_re_gt a).isPreconnected (hab.trans_lt hb) hn

private lemma cpowReal_deriv {x : ℝ} (hx : 0 < x) (r : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ r) (r * (x : ℂ) ^ (r - 1)) x := by
  by_cases hr : r = 0
  · simp only [hr, cpow_zero, zero_mul]
    exact hasDerivAt_const x 1
  · exact hasDerivAt_ofReal_cpow_const hx.ne' hr

private lemma cpowReal_intervalIntegrable (r : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ r) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun x hx => (cpowReal_deriv (ha.trans_le hx.1) r).continuousAt.continuousWithinAt

/-- Two integrations by parts express the trapezoid error as the integral of
`(x - a) * (b - x) / 2` times the second derivative. -/
private lemma trap_bound (s : ℂ) {a b r : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hr : -s.re - 2 ≤ r) (hr₀ : r ≤ 0) :
    ‖((b - a : ℝ) : ℂ) * ((invPower s a + invPower s b) / 2) -
        ∫ x in a..b, invPower s x‖ ≤
      (b - a) ^ 3 / 2 * (‖s‖ * ‖s + 1‖ * a ^ r) := by
  let f := invPower s
  let f' (x : ℝ) := (-s) * (x : ℂ) ^ (-s - 1)
  let f'' (x : ℝ) := (-s) * ((-s - 1) * (x : ℂ) ^ (-s - 1 - 1))
  let g (x : ℝ) := x - (a + b) / 2
  let p (x : ℝ) := (x - a) * (b - x) / 2
  have ha₀ : 0 < a := by linarith
  have hx₀ (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x := ha₀.trans_le ((uIcc_of_le hab) ▸ hx).1
  have hdf (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f (f' x) x := cpowReal_deriv (hx₀ x hx) _
  have hddf (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt f' (f'' x) x :=
    (cpowReal_deriv (hx₀ x hx) _).const_mul _
  have hif' : IntervalIntegrable f' volume a b := (cpowReal_intervalIntegrable _ ha₀ hab).const_mul _
  have hif'' : IntervalIntegrable f'' volume a b :=
    ((cpowReal_intervalIntegrable _ ha₀ hab).const_mul _).const_mul _
  have hdg (x : ℝ) : HasDerivAt g 1 x := (hasDerivAt_id x).sub_const _
  have hdp (x : ℝ) : HasDerivAt p (-g x) x := by
    have h := (((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_const x b).sub
      (hasDerivAt_id x))).div_const 2
    change HasDerivAt p ((1 * (b - x) + (x - a) * (0 - 1)) / 2) x at h
    have he : (1 * (b - x) + (x - a) * (0 - 1)) / 2 = -g x := by dsimp [g]; ring
    rwa [he] at h
  have h₁ := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (fun x _ => hdg x) hdf (intervalIntegrable_const (c := (1 : ℝ))) hif'
  have h₂ := intervalIntegral.integral_smul_deriv_eq_deriv_smul
    (fun x _ => hdp x) hddf ((by fun_prop : Continuous fun x => -g x).intervalIntegrable _ _) hif''
  simp only [neg_smul, intervalIntegral.integral_neg, show p a = 0 by simp [p],
    show p b = 0 by simp [p], zero_smul, sub_self, zero_sub, neg_neg] at h₂
  rw [h₁] at h₂
  have he : (∫ x in a..b, p x • f'' x) =
      ((b - a : ℝ) : ℂ) * ((f a + f b) / 2) - ∫ x in a..b, f x := by
    rw [h₂]
    simp only [one_smul, g, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [← show (‖(∫ x in a..b, p x • f'' x)‖) = _ from congrArg norm he]
  convert intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (b - a) ^ 2 / 2 * (‖s‖ * ‖s + 1‖ * a ^ r)) (f := fun x => p x • f'' x) ?_ using 1
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring
  · intro x hx
    rw [uIoc_of_le hab] at hx
    have hx₁ : 1 ≤ x := ha.trans hx.1.le
    have hp₀ : 0 ≤ p x :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2)) (by norm_num)
    have hp : ‖p x‖ ≤ (b - a) ^ 2 / 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hp₀]
      change (x - a) * (b - x) / 2 ≤ (b - a) ^ 2 / 2
      rw [sq, div_le_div_iff_of_pos_right (by norm_num)]
      exact mul_le_mul (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
    have hf : ‖f'' x‖ ≤ ‖s‖ * ‖s + 1‖ * a ^ r := by
      simp only [f'', norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x),
        sub_re, neg_re, one_re]
      rw [show -s - 1 = -(s + 1) by ring, norm_neg, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos ha₀ hx.1.le hr₀)
    rw [norm_smul]
    exact mul_le_mul hp hf (norm_nonneg _) (by positivity)

private noncomputable def powerAt (s : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1) ^ (-s)

private lemma powerAt_real (s : ℂ) (n : ℕ) : powerAt s n = invPower s ((n : ℝ) + 1) := by
  simp [powerAt, invPower]

private lemma differentiable_powerAt (n : ℕ) : Differentiable ℂ (fun s => powerAt s n) := by
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  simp only [powerAt, cpow_def_of_ne_zero hn]
  fun_prop

private noncomputable def trapNumerator (s : ℂ) (w n : ℕ) : ℂ :=
  (s - 1) * (w : ℂ) / 2 * (powerAt s n + powerAt s (n + w)) +
    (powerAt (s - 1) (n + w) - powerAt (s - 1) n)

private lemma trapNumerator_eq (s : ℂ) (w n : ℕ) (hs : s ≠ 1) :
    trapNumerator s w n = (s - 1) *
      ((w : ℂ) * ((powerAt s n + powerAt s (n + w)) / 2) -
        ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + w), invPower s x) := by
  have ha : 0 < (n : ℝ) + 1 := by positivity
  have hab : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + w := by simp
  have h := @integral_cpow ((n : ℝ) + 1) ((n : ℝ) + 1 + w) (-s)
    (Or.inr ⟨by simpa, by rw [uIcc_of_le hab]; exact fun h => ha.not_ge h.1⟩)
  change (∫ x in ((n : ℝ) + 1)..((n : ℝ) + 1 + w), invPower s x) = _ at h
  rw [h]
  simp only [trapNumerator, powerAt, Nat.cast_add, ofReal_add, ofReal_natCast, ofReal_one]
  rw [show -s + 1 = -(s - 1) by ring,
    show (n : ℂ) + 1 + w = (n : ℂ) + w + 1 by ring]
  field_simp [sub_ne_zero.mpr hs]
  ring

private lemma differentiable_trapNumerator (w n : ℕ) :
    Differentiable ℂ (fun s => trapNumerator s w n) := by
  have h := (differentiable_powerAt n).add (differentiable_powerAt (n + w))
  have h' := (differentiable_powerAt (n + w)).sub (differentiable_powerAt n)
  exact ((((differentiable_id.sub_const 1).mul_const (w : ℂ)).div_const 2).mul h).add
    (h'.comp (differentiable_id.sub_const 1))

private lemma trapNumerator_bound (s : ℂ) (w n : ℕ) {r : ℝ}
    (hr : -s.re - 2 ≤ r) (hr₀ : r ≤ 0) :
    ‖trapNumerator s w n‖ ≤ ‖s - 1‖ * ((w : ℝ) ^ 3 / 2 * (‖s‖ * ‖s + 1‖ * ((n : ℝ) + 1) ^ r)) := by
  by_cases hs : s = 1
  · subst s
    simp [trapNumerator, powerAt]
  rw [trapNumerator_eq s w n hs, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hh := trap_bound s (a := (n : ℝ) + 1) (b := (n : ℝ) + 1 + w) (by simp) (by simp) hr hr₀
  rw [add_sub_cancel_left] at hh
  have hn : (n : ℝ) + 1 + w = ((n + w : ℕ) : ℝ) + 1 := by push_cast; ring
  rwa [powerAt_real, powerAt_real, ← hn]

private lemma summable_trapNumerator (s : ℂ) (hs : -1 < s.re) (w : ℕ) :
    Summable (fun n => ‖trapNumerator s w n‖) := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re - 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re - 2 < -1))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (((hp.mul_left (‖s‖ * ‖s + 1‖)).mul_left ((w : ℝ) ^ 3 / 2)).mul_left ‖s - 1‖)
  exact trapNumerator_bound s w n le_rfl (by linarith)

private lemma term_trapezoid (s : ℂ) (n : ℕ) (hs : s ≠ 1) :
    trapNumerator s 1 n = (s - 1) * trapezoidTerm s n := by
  rw [trapNumerator_eq s 1 n hs]
  simp [trapezoidTerm, powerAt_real, add_assoc]

private lemma term_symmetric (s : ℂ) (n : ℕ) : trapNumerator s 2 n = symmetricTerm s n := by
  have hbase (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hg (k : ℕ) : powerAt (s - 1) k = ((k : ℂ) + 1) * powerAt s k := by
    simp only [powerAt]
    rw [show -(s - 1) = 1 + -s by ring, cpow_add _ _ (hbase k), cpow_one]
  rw [trapNumerator, hg, hg]
  simp only [symmetricTerm, powerAt, Nat.cast_add, Nat.cast_ofNat, cpow_neg]
  rw [show (n : ℂ) + 2 - 1 = (n : ℂ) + 1 by ring]
  simp only [div_eq_mul_inv]
  ring

private lemma summable_powerAt {s : ℂ} (hs : 1 < s.re) : Summable (powerAt s) := by
  unfold powerAt
  simpa only [powerAt, Nat.cast_add, Nat.cast_one, cpow_neg, one_div] using
    (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)

private lemma hasSum_powerAt {s : ℂ} (hs : 1 < s.re) : HasSum (powerAt s) (riemannZeta s) := by
  have he : (∑' n, powerAt s n) = riemannZeta s := by
    simpa only [powerAt, cpow_neg, one_div] using (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm
  exact he ▸ (summable_powerAt hs).hasSum

private lemma zeta₁_eq_mul {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

private lemma differentiable_trapSum (w : ℕ) :
    DifferentiableOn ℂ (fun z => ∑' n, trapNumerator z w n) {z : ℂ | -1 < z.re} := by
  intro s hs
  change -1 < s.re at hs
  let r := (s.re - 1) / 2
  let R := ‖s‖ + 1
  let U := {z : ℂ | r < z.re} ∩ Metric.ball 0 R
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hmem : s ∈ U := ⟨by change r < s.re; dsimp [r]; linarith,
    by rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith⟩
  have hp : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-r - 2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by dsimp [r]; linarith))
  let C := (R + 1) * ((w : ℝ) ^ 3 / 2 * (R * (R + 1)))
  have hd : DifferentiableOn ℂ (fun z => ∑' n, trapNumerator z w n) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hp.mul_left C)
      (fun n => (differentiable_trapNumerator w n).differentiableOn) ho ?_
    intro n z hz
    have hz₁ : r < z.re := hz.1
    have hz₂ : ‖z‖ ≤ R := by
      have hb := Metric.mem_ball.mp hz.2
      rw [dist_zero_right] at hb
      exact hb.le
    have hn₁ : ‖z - 1‖ ≤ R + 1 := by simpa using (norm_sub_le z 1).trans (add_le_add_left hz₂ ‖(1 : ℂ)‖)
    have hn₂ : ‖z + 1‖ ≤ R + 1 := by simpa using (norm_add_le z 1).trans (add_le_add_left hz₂ ‖(1 : ℂ)‖)
    calc
      ‖trapNumerator z w n‖ ≤ _ := trapNumerator_bound z w n
        (by linarith : -z.re - 2 ≤ -r - 2) (by dsimp [r]; linarith)
      _ ≤ (R + 1) * ((w : ℝ) ^ 3 / 2 * (R * (R + 1) * ((n : ℝ) + 1) ^ (-r - 2))) := by
        gcongr
      _ = C * ((n : ℝ) + 1) ^ (-r - 2) := by dsimp [C]; ring
  exact (hd.differentiableAt (ho.mem_nhds hmem)).differentiableWithinAt

/-- The sum-minus-integral argument of Paul Garrett, applied to the trapezoid rule. -/
private lemma sum_trapNumerator (w : ℕ) (s : ℂ) (hs : -1 < s.re) :
    (∑' n, trapNumerator s w n) = (w : ℂ) * riemannZeta₁ s -
      ((s - 1) * (w : ℂ) / 2 * ∑ n ∈ Finset.range w, powerAt s n) -
      ∑ n ∈ Finset.range w, powerAt (s - 1) n := by
  let g (z : ℂ) := (w : ℂ) * riemannZeta₁ z -
    ((z - 1) * (w : ℂ) / 2 * ∑ n ∈ Finset.range w, powerAt z n) -
    ∑ n ∈ Finset.range w, powerAt (z - 1) n
  change (∑' n, trapNumerator s w n) = g s
  have hg : Differentiable ℂ g := by
    unfold g
    exact ((differentiable_riemannZeta₁.const_mul _).sub
      ((((differentiable_id.sub_const 1).mul_const (w : ℂ)).div_const 2).mul
        (Differentiable.fun_sum fun n _ => differentiable_powerAt n))).sub
      (Differentiable.fun_sum fun n _ => (differentiable_powerAt n).comp (differentiable_id.sub_const 1))
  refine continue_halfPlane (a := -1) (b := 2) (by norm_num)
    (differentiable_trapSum w) hg.differentiableOn (fun z hz => ?_) s hs
  have hz₁ : 1 < z.re := by linarith
  have hz₂ : 1 < (z - 1).re := by simp; linarith
  have hzne : z ≠ 1 := by intro e; subst z; simp at hz₁
  have hF := summable_powerAt hz₁
  have hG := summable_powerAt hz₂
  have hF' := (summable_nat_add_iff w).mpr hF
  have hG' := (summable_nat_add_iff w).mpr hG
  have hζ := (hasSum_powerAt hz₁).tsum_eq
  have hshift {f : ℕ → ℂ} (hf : Summable f) :
      (∑' n, f (n + w)) = (∑' n, f n) - ∑ n ∈ Finset.range w, f n :=
    eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add w)
  simp only [g, trapNumerator]
  rw [Summable.tsum_add ((hF.add hF').mul_left _) (hG'.sub hG),
    Summable.tsum_sub hG' hG, tsum_mul_left, Summable.tsum_add hF hF', hshift hF, hshift hG,
    hζ, zeta₁_eq_mul hzne]
  ring

private lemma first_expansions (s : ℂ) (hs : -1 < s.re) (hs₁ : s ≠ 1) :
    Summable (fun n : ℕ => ‖symmetricTerm s n‖) ∧
    Summable (fun n : ℕ => ‖trapezoidTerm s n‖) ∧
    riemannZeta s =
      (s + (s + 1) / (2 : ℂ) ^ s + ∑' n : ℕ, symmetricTerm s n) / (2 * (s - 1)) ∧
    riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trapezoidTerm s n := by
  have h₁ := sub_ne_zero.mpr hs₁
  have ht : Summable (fun n => ‖trapezoidTerm s n‖) := by
    have h := (summable_trapNumerator s hs 1).mul_left ‖(s - 1)⁻¹‖
    have he (n : ℕ) : ‖(s - 1)⁻¹‖ * ‖trapNumerator s 1 n‖ = ‖trapezoidTerm s n‖ := by
      rw [term_trapezoid s n hs₁, ← norm_mul, ← mul_assoc, inv_mul_cancel₀ h₁, one_mul]
    simpa only [he] using h
  refine ⟨by simpa only [term_symmetric] using summable_trapNumerator s hs 2, ht, ?_, ?_⟩
  · have h := sum_trapNumerator 2 s hs
    simp only [term_symmetric, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.cast_ofNat, powerAt, Nat.cast_zero, zero_add, one_cpow, Nat.cast_one,
      one_add_one_eq_two] at h
    rw [zeta₁_eq_mul hs₁, show -(s - 1) = 1 + -s by ring, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
      cpow_one, cpow_neg] at h
    apply (eq_div_iff (mul_ne_zero (by norm_num) h₁)).mpr
    linear_combination -h
  · have h := sum_trapNumerator 1 s hs
    simp only [term_trapezoid s _ hs₁, tsum_mul_left, Finset.sum_range_one, powerAt,
      Nat.cast_zero, zero_add, one_cpow, Nat.cast_one, mul_one, one_mul, zeta₁_eq_mul hs₁] at h
    field_simp [h₁]
    linear_combination -2 * h

private noncomputable def hasseBase (t : ℝ) : ℝ := 1 - Real.exp (-t)

private noncomputable def hasseKernel (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * hasseBase t ^ n / ((n : ℝ) + 1)

private lemma hasseBase_pos {t : ℝ} (ht : 0 < t) : 0 < hasseBase t := by
  unfold hasseBase
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))

private lemma hasseBase_lt_one (t : ℝ) : hasseBase t < 1 := by
  unfold hasseBase
  linarith [Real.exp_pos (-t)]

private lemma hasseBase_le_self (t : ℝ) : hasseBase t ≤ t := by
  unfold hasseBase
  linarith [Real.add_one_le_exp (-t)]

private lemma hasseKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ hasseKernel n t := by
  unfold hasseKernel
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hasseBase_pos ht).le _)) (by positivity)

private lemma hasseKernel_le_exp (n : ℕ) {t : ℝ} (ht : 0 < t) :
    hasseKernel n t ≤ Real.exp (-t) := by
  have hp : hasseBase t ^ n ≤ 1 := pow_le_one₀ (hasseBase_pos ht).le (hasseBase_lt_one t).le
  have hn : 0 ≤ (n : ℝ) := by positivity
  unfold hasseKernel
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  exact (mul_le_of_le_one_right (Real.exp_pos _).le hp).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))

private lemma hasseKernel_le_pow (n : ℕ) {t : ℝ} (ht : 0 < t) : hasseKernel n t ≤ t ^ n := by
  have hq := (hasseBase_pos ht).le
  have hp : hasseBase t ^ n ≤ t ^ n := pow_le_pow_left₀ hq (hasseBase_le_self t) _
  unfold hasseKernel
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  refine (mul_le_of_le_one_left (pow_nonneg hq _) (Real.exp_le_one_iff.mpr (by linarith))).trans ?_
  exact hp.trans (le_mul_of_one_le_right (pow_nonneg ht.le n) (le_add_of_nonneg_left (Nat.cast_nonneg n)))

private lemma hasseKernel_local (n : ℕ) :
    LocallyIntegrableOn (fun t => (hasseKernel n t : ℂ)) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  have h : Continuous (hasseKernel n) := by unfold hasseKernel hasseBase; fun_prop
  exact (Complex.continuous_ofReal.comp h).continuousOn

private lemma hasseKernel_top (n : ℕ) :
    (fun t => (hasseKernel n t : ℂ)) =O[atTop] (fun t => Real.exp (-(1 : ℝ) * t)) := by
  refine isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  simpa [norm_real, Real.norm_eq_abs, abs_of_nonneg (hasseKernel_nonneg n ht),
    abs_of_pos (Real.exp_pos _)] using hasseKernel_le_exp n ht

private lemma hasseKernel_zero (n : ℕ) :
    (fun t => (hasseKernel n t : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(-(n : ℝ)))) := by
  refine isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simpa [norm_real, Real.norm_eq_abs, abs_of_nonneg (hasseKernel_nonneg n ht),
    abs_of_pos ht, abs_of_nonneg (pow_nonneg ht.le n), Real.rpow_natCast] using hasseKernel_le_pow n ht

private noncomputable def hasseMellin (n : ℕ) (s : ℂ) : ℂ :=
  mellin (fun t => (hasseKernel n t : ℂ)) (s - 1)

private lemma hasseMellin_convergent (n : ℕ) {s : ℂ} (hs : 1 - (n : ℝ) < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1 - 1) * (hasseKernel n t : ℂ)) (Ioi 0) := by
  have h := mellinConvergent_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1)
    (hasseKernel_local n) (hasseKernel_top n) (hasseKernel_zero n) (s := s - 1)
    (by simp only [sub_re, one_re]; linarith)
  simpa only [MellinConvergent, smul_eq_mul] using h

private lemma hasseMellin_differentiable (n : ℕ) :
    DifferentiableOn ℂ (hasseMellin n) {z : ℂ | 1 - (n : ℝ) < z.re} := by
  intro s hs
  have h := mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 1)
    (hasseKernel_local n) (hasseKernel_top n) (hasseKernel_zero n) (s := s - 1)
    (by simp only [sub_re, one_re]; change 1 - (n : ℝ) < s.re at hs; linarith)
  exact (h.comp s (differentiableAt_id.sub_const 1)).differentiableWithinAt

private lemma hasseTerm_differentiable (n : ℕ) : Differentiable ℂ (fun s => hasseTerm s n) := by
  have hp (j : ℕ) : Differentiable ℂ (fun s => ((j : ℂ) + 1) ^ ((1 : ℂ) - s)) := by
    simpa only [Function.comp_def, id_eq, powerAt, neg_sub] using
      (differentiable_powerAt j).comp (differentiable_id.sub_const 1)
  unfold hasseTerm
  exact (Differentiable.fun_sum fun j _ => (hp j).const_mul _).div_const _

private noncomputable def kernelCoeff (n j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * (n.choose j : ℂ) / ((n : ℂ) + 1)

private lemma hasseKernel_binomial (n : ℕ) (t : ℝ) :
    HasSum (fun j : Fin (n + 1) => kernelCoeff n j.val * (Real.exp (-((j.val : ℝ) + 1) * t) : ℂ))
      (hasseKernel n t : ℂ) := by
  convert hasSum_fintype
    (fun j : Fin (n + 1) => kernelCoeff n j.val * (Real.exp (-((j.val : ℝ) + 1) * t) : ℂ)) using 1
  rw [Fin.sum_univ_eq_sum_range (fun j => kernelCoeff n j * (Real.exp (-((j : ℝ) + 1) * t) : ℂ))]
  have hb : (hasseBase t : ℂ) ^ n =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j * (n.choose j : ℂ) * (Real.exp (-t) : ℂ) ^ j := by
    rw [hasseBase, ofReal_sub, ofReal_one, sub_eq_neg_add, add_pow]
    exact Finset.sum_congr rfl (fun j _ => by rw [neg_pow]; simp; ring)
  simp only [hasseKernel, ofReal_div, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one, ofReal_pow]
  rw [hb, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show -((j : ℝ) + 1) * t = -t + (j : ℝ) * (-t) by ring, Real.exp_add, Real.exp_nat_mul,
    ofReal_mul, ofReal_pow, kernelCoeff]
  ring

/-- The zero of order `n` in the kernel allows the Mellin formula to continue to
`1 - n < re s`. -/
private lemma hasseTerm_eq_mellin (n : ℕ) (s : ℂ) (hs : 1 - (n : ℝ) < s.re) :
    hasseTerm s n = (Gamma (s - 1))⁻¹ * hasseMellin n s := by
  have hΓ := differentiable_one_div_Gamma.comp (differentiable_id.sub_const (1 : ℂ))
  refine continue_halfPlane (a := 1 - (n : ℝ)) (b := 1) (by simp)
    (hasseTerm_differentiable n).differentiableOn (hΓ.differentiableOn.mul (hasseMellin_differentiable n))
    (fun z hz => ?_) s hs
  have hz' : 0 < (z - 1).re := by simp; linarith
  have h := hasSum_mellin (ι := Fin (n + 1)) (a := fun j => kernelCoeff n j.val)
    (p := fun j => (j.val : ℝ) + 1) (s := z - 1) (F := fun t => (hasseKernel n t : ℂ))
    (fun _ => Or.inr (by positivity)) hz' (fun t _ => hasseKernel_binomial n t) (Summable.of_finite)
  change hasseTerm z n = (Gamma (z - 1))⁻¹ * hasseMellin n z
  rw [hasseMellin, ← h.tsum_eq, tsum_fintype, Fin.sum_univ_eq_sum_range
    (fun j => Gamma (z - 1) * kernelCoeff n j / (((j : ℝ) + 1 : ℝ) : ℂ) ^ (z - 1))]
  rw [hasseTerm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [kernelCoeff, ofReal_add, ofReal_natCast, ofReal_one, show 1 - z = -(z - 1) by ring, cpow_neg]
  simp only [div_eq_mul_inv]
  calc
    _ = ((Gamma (z - 1))⁻¹ * Gamma (z - 1)) *
        ((-1 : ℂ) ^ j * (n.choose j : ℂ) * (((j : ℂ) + 1) ^ (z - 1))⁻¹ * ((n : ℂ) + 1)⁻¹) := by
      rw [inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hz'), one_mul]
    _ = _ := by ring

/-- The logarithmic series divided by its argument, as in `mo-173492.lean` by Ian Qvist. -/
private lemma hasSum_log_div {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    HasSum (fun n : ℕ => x ^ n / ((n : ℝ) + 1)) (-Real.log (1 - x) / x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hx₀])
  refine (h.div_const x).congr_fun (fun n => ?_)
  rw [pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ hx₀.ne']

private lemma hasSum_log_kernel {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => hasseBase t ^ n / ((n : ℝ) + 1)) (t / hasseBase t) := by
  have hl : -Real.log (1 - hasseBase t) = t := by simp [hasseBase]
  have h := hasSum_log_div (hasseBase_pos ht) (hasseBase_lt_one t)
  rwa [hl] at h

private lemma hasseBase_ratio_le {t : ℝ} (ht : 0 < t) : t / hasseBase t ≤ 1 + t := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  apply (div_le_iff₀ (hasseBase_pos ht)).2
  unfold hasseBase
  nlinarith

private lemma hasseKernel_sum_bound (N : ℕ) (F : Finset ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ n ∈ F, hasseKernel (n + N) t ≤ Real.exp (-t) * t ^ N * (1 + t) := by
  have hq := (hasseBase_pos ht).le
  have he := (Real.exp_pos (-t)).le
  have hF : ∑ n ∈ F, hasseBase t ^ n / ((n : ℝ) + 1) ≤ t / hasseBase t := by
    rw [← (hasSum_log_kernel ht).tsum_eq]
    exact (hasSum_log_kernel ht).summable.sum_le_tsum F (fun n _ => div_nonneg (pow_nonneg hq n) (by positivity))
  calc
    _ ≤ ∑ n ∈ F, Real.exp (-t) * hasseBase t ^ N * (hasseBase t ^ n / ((n : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro n _
      rw [hasseKernel, pow_add, Nat.cast_add]
      calc
        _ ≤ (Real.exp (-t) * (hasseBase t ^ n * hasseBase t ^ N)) / ((n : ℝ) + 1) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) N]
        _ = _ := by ring
    _ = Real.exp (-t) * hasseBase t ^ N * (∑ n ∈ F, hasseBase t ^ n / ((n : ℝ) + 1)) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-t) * hasseBase t ^ N * (t / hasseBase t) :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ _ := by
      apply mul_le_mul _ (hasseBase_ratio_le ht) (div_nonneg ht.le hq) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (hasseBase_le_self t) N) he

private noncomputable def weightedKernel (n : ℕ) (r t : ℝ) : ℝ :=
  t ^ (r - 1 - 1) * hasseKernel n t

private lemma weightedKernel_eq_norm (n : ℕ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    weightedKernel n s.re t = ‖(t : ℂ) ^ (s - 1 - 1) * (hasseKernel n t : ℂ)‖ := by
  simp [weightedKernel, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
    norm_real, Real.norm_eq_abs, abs_of_nonneg (hasseKernel_nonneg n ht)]

private lemma weightedKernel_integrable (n : ℕ) {r : ℝ} (hr : 1 - (n : ℝ) < r) :
    IntegrableOn (weightedKernel n r) (Ioi 0) := by
  have h := (hasseMellin_convergent n (s := (r : ℂ)) (by simpa using hr)).norm
  refine h.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact (weightedKernel_eq_norm n (r : ℂ) ht).symm

private lemma tail_index_bound (N n : ℕ) : 1 - ((n + N : ℕ) : ℝ) ≤ 1 - (N : ℝ) := by
  rw [Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The logarithmic series bounds the partial sums of the weighted kernels by
a sum of two gamma integrands. -/
private lemma summable_weightedKernel (N : ℕ) {r : ℝ} (hr : 1 - (N : ℝ) < r) :
    Summable (fun n => ∫ t in Ioi 0, weightedKernel (n + N) r t) := by
  let d := r - 1 - 1 + (N : ℝ)
  let C (t : ℝ) := t ^ d * Real.exp (-t) + t ^ (d + 1) * Real.exp (-t)
  have hγ {a : ℝ} (ha : -1 < a) : IntegrableOn (fun t => t ^ a * Real.exp (-t)) (Ioi 0) := by
    simpa only [add_sub_cancel_right, mul_comm] using Real.GammaIntegral_convergent (s := a + 1) (by linarith)
  have hC : IntegrableOn C (Ioi 0) := (hγ (by dsimp [d]; linarith)).add (hγ (by dsimp [d]; linarith))
  have hw (n : ℕ) : IntegrableOn (weightedKernel (n + N) r) (Ioi 0) :=
    weightedKernel_integrable _ ((tail_index_bound N n).trans_lt hr)
  apply summable_of_sum_le (c := ∫ t in Ioi 0, C t)
  · intro n
    apply setIntegral_nonneg measurableSet_Ioi
    intro t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (hasseKernel_nonneg _ ht)
  · intro F
    rw [← integral_finsetSum F (fun n _ => hw n)]
    refine setIntegral_mono_on (integrable_finsetSum F (fun n _ => hw n)) hC measurableSet_Ioi ?_
    intro t (ht : 0 < t)
    simp only [weightedKernel, ← Finset.mul_sum]
    calc
      _ ≤ t ^ (r - 1 - 1) * (Real.exp (-t) * t ^ N * (1 + t)) :=
        mul_le_mul_of_nonneg_left (hasseKernel_sum_bound N F ht) (Real.rpow_nonneg ht.le _)
      _ = C t := by
        simp only [C, d, Real.rpow_add ht, Real.rpow_natCast, Real.rpow_one]
        ring

private lemma mellin_norm_le (n : ℕ) (s : ℂ) :
    ‖hasseMellin n s‖ ≤ ∫ t in Ioi 0, weightedKernel n s.re t := by
  unfold hasseMellin mellin
  simp only [smul_eq_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (weightedKernel_eq_norm n s ht).symm)

private lemma summable_hasseTerm_norm (s : ℂ) : Summable (fun n => ‖hasseTerm s n‖) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 - s.re)
  have hN' : 1 - (N : ℝ) < s.re := by linarith
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_weightedKernel N hN').mul_left ‖(Gamma (s - 1))⁻¹‖)
  rw [hasseTerm_eq_mellin _ s ((tail_index_bound N n).trans_lt hN'), norm_mul]
  exact mul_le_mul_of_nonneg_left (mellin_norm_le _ s) (norm_nonneg _)

private lemma mellin_norm_le_strip (n : ℕ) {s : ℂ} {r₁ r₂ : ℝ}
    (h₁ : 1 - (n : ℝ) < r₁) (hs₁ : r₁ ≤ s.re) (hs₂ : s.re ≤ r₂) :
    ‖hasseMellin n s‖ ≤ (∫ t in Ioi 0, weightedKernel n r₁ t) +
      ∫ t in Ioi 0, weightedKernel n r₂ t := by
  refine (mellin_norm_le n s).trans ?_
  have hi₁ := weightedKernel_integrable n h₁
  have hi₂ := weightedKernel_integrable n (h₁.trans_le (hs₁.trans hs₂))
  rw [← integral_add hi₁ hi₂]
  refine setIntegral_mono_on (weightedKernel_integrable n (h₁.trans_le hs₁))
    (hi₁.add hi₂) measurableSet_Ioi ?_
  intro t (ht : 0 < t)
  have hk := hasseKernel_nonneg n ht
  have h (a : ℝ) : 0 ≤ weightedKernel n a t := mul_nonneg (Real.rpow_nonneg ht.le _) hk
  by_cases ht₁ : t ≤ 1
  · apply le_add_of_le_of_nonneg _ (h r₂)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)) hk
  · apply le_add_of_nonneg_of_le (h r₁)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht₁) (by linarith)) hk

private lemma differentiable_hasseSum : Differentiable ℂ (fun s => ∑' n, hasseTerm s n) := by
  intro s
  let r₁ := s.re - 1
  let r₂ := s.re + 1
  let U : Set ℂ := {z | r₁ < z.re} ∩ {z | z.re < r₂}
  have hopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ U := ⟨by change s.re - 1 < s.re; linarith, by change s.re < s.re + 1; linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 - r₁)
  have hN₁ : 1 - (N : ℝ) < r₁ := by linarith
  have hN₂ : 1 - (N : ℝ) < r₂ := by dsimp [r₁, r₂] at *; linarith
  have hn (n : ℕ) (z : ℂ) (hz : z ∈ U) : 1 - ((n + N : ℕ) : ℝ) < z.re :=
    ((tail_index_bound N n).trans_lt hN₁).trans hz.1
  have hM : DifferentiableOn ℂ (fun z => ∑' n, hasseMellin (n + N) z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_weightedKernel N hN₁).add (summable_weightedKernel N hN₂))
      (fun n => (hasseMellin_differentiable (n + N)).mono (fun z hz => hn n z hz)) hopen ?_
    intro n z hz
    exact mellin_norm_le_strip (n + N) ((tail_index_bound N n).trans_lt hN₁) hz.1.le hz.2.le
  have hΓ := differentiable_one_div_Gamma.comp (differentiable_id.sub_const (1 : ℂ))
  have hFin : Differentiable ℂ (fun z => ∑ n ∈ Finset.range N, hasseTerm z n) :=
    Differentiable.fun_sum fun n _ => hasseTerm_differentiable n
  apply ((hFin.differentiableOn.add (hΓ.differentiableOn.mul hM)).congr ?_).differentiableAt
    (hopen.mem_nhds hsU)
  intro z hz
  rw [← (summable_hasseTerm_norm z).of_norm.sum_add_tsum_nat_add N]
  simp_rw [hasseTerm_eq_mellin _ z (hn _ z hz), tsum_mul_left]
  rfl

private lemma hasSum_exp_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (1 : ℂ) * (Real.exp (-((n : ℝ) + 1) * t) : ℂ))
      ((Real.exp (-t) / hasseBase t : ℝ) : ℂ) := by
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))).mul_left (Real.exp (-t))
  rw [← div_eq_mul_inv] at h
  refine (Complex.hasSum_ofReal.mpr h).congr_fun ?_
  intro n
  rw [one_mul, ofReal_inj, show -((n : ℝ) + 1) * t = -t + (n : ℝ) * (-t) by ring,
    Real.exp_add, Real.exp_nat_mul]

private lemma mellin_exp_series {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((Real.exp (-t) / hasseBase t : ℝ) : ℂ)) s = Gamma s * riemannZeta s := by
  have hnorm : Summable (fun n : ℕ => ‖(1 : ℂ)‖ / ((n : ℝ) + 1) ^ s.re) := by
    refine (summable_powerAt hs).norm.congr (fun n => ?_)
    rw [powerAt_real, invPower, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re,
      Real.rpow_neg (by positivity), norm_one, one_div]
  have h := hasSum_mellin (s := s) (a := fun _ : ℕ => (1 : ℂ)) (p := fun n => (n : ℝ) + 1)
    (fun _ => Or.inr (by positivity)) (by linarith) (fun t ht => hasSum_exp_series ht) hnorm
  apply h.unique
  refine ((hasSum_powerAt hs).mul_left (Gamma s)).congr_fun (fun n => ?_)
  simp [powerAt, cpow_neg, div_eq_mul_inv]

private lemma sum_hasseMellin {s : ℂ} (hs : 1 < s.re) :
    (∑' n, hasseMellin n s) = mellin (fun t => ((Real.exp (-t) / hasseBase t : ℝ) : ℂ)) s := by
  have hn (n : ℕ) : 1 - (n : ℝ) < s.re := (sub_le_self _ (Nat.cast_nonneg _)).trans_lt hs
  have hnorm : Summable (fun n : ℕ => ∫ t : ℝ in Ioi 0,
      ‖(t : ℂ) ^ (s - 1 - 1) * (hasseKernel n t : ℂ)‖) := by
    refine (summable_weightedKernel 0 (by simpa using hs)).congr (fun n => ?_)
    simp only [Nat.add_zero]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => weightedKernel_eq_norm n s ht)
  simp only [hasseMellin, mellin, smul_eq_mul]
  rw [integral_tsum_of_summable_integral_norm
    (fun n => hasseMellin_convergent n (hn n)) hnorm]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
  have hK : HasSum (fun n => (hasseKernel n t : ℂ))
      ((Real.exp (-t) * (t / hasseBase t) : ℝ) : ℂ) := by
    apply Complex.hasSum_ofReal.mpr
    simpa only [hasseKernel, mul_div_assoc] using (hasSum_log_kernel ht).mul_left (Real.exp (-t))
  rw [tsum_mul_left, hK.tsum_eq]
  have hp : (t : ℂ) ^ (s - 1 - 1) * (t : ℂ) = (t : ℂ) ^ (s - 1) := by
    calc
      _ = (t : ℂ) ^ (s - 1 - 1) * (t : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
      _ = _ := by rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), sub_add_cancel]
  rw [← hp]
  simp only [ofReal_mul, ofReal_div]
  ring

private lemma sum_hasse_on_right {s : ℂ} (hs : 1 < s.re) :
    (∑' n, hasseTerm s n) = riemannZeta₁ s := by
  have hne : s ≠ 1 := by intro he; subst s; simp at hs
  have hΓ := Gamma_ne_zero_of_re_pos (show 0 < (s - 1).re by simpa using hs)
  have hn (n : ℕ) : 1 - (n : ℝ) < s.re := (sub_le_self _ (Nat.cast_nonneg _)).trans_lt hs
  simp_rw [fun n => hasseTerm_eq_mellin n s (hn n), tsum_mul_left]
  have hg := Gamma_add_one (s - 1) (sub_ne_zero.mpr hne)
  rw [sub_add_cancel] at hg
  rw [sum_hasseMellin hs, mellin_exp_series hs, zeta₁_eq_mul hne, hg]
  field_simp [hΓ]

private lemma hasse_expansion (s : ℂ) (hs : s ≠ 1) :
    Summable (fun n : ℕ => ‖hasseTerm s n‖) ∧
      riemannZeta s = (∑' n : ℕ, hasseTerm s n) / (s - 1) := by
  refine ⟨summable_hasseTerm_norm s, ?_⟩
  have he := continue_halfPlane (a := min (s.re - 1) 1) (b := 1) (min_le_right _ _)
    differentiable_hasseSum.differentiableOn differentiable_riemannZeta₁.differentiableOn
    (fun _ hz => sum_hasse_on_right hz) s ((min_le_left _ _).trans_lt (by linarith))
  rw [he, zeta₁_eq_mul hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hs)]

end OMA.Mo192124

open OMA.Mo192124

theorem OMA.solution : type_of% @OMA.S_mo_192124.main := by
  constructor
  · exact first_expansions
  · exact hasse_expansion
