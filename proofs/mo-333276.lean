import OMAStatements.S_mo_333276
import Mathlib

/-!
For $T>0$, completing the square in the two exponential terms of the cosine
gives a Gaussian centered at $w$ and a reflected Gaussian centered at $-w$.
On the region $|\operatorname{Im}w|<\min(\pi/8,\operatorname{Re}w)$, a contour
shift gives a locally uniform limit proportional to the analytic kernel as
$T\to\infty$.

The fourth-moment theta series has a zero in the right half-plane. Its
imaginary period gives zeros of the analytic kernel in the region above by
locally uniform convergence and the maximum modulus principle.
-/

open OMA.S_mo_333276
open Complex Set Filter MeasureTheory Metric
open scoped Topology

private def halfPlane : Set ℂ := {q | 0 < q.re}

private noncomputable def thetaTerm (p n : ℕ) (q : ℂ) : ℂ :=
  ((n : ℂ) + 1) ^ p * Complex.exp (-(Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * q)

private noncomputable def thetaSum (p : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, thetaTerm p n q

private lemma theta_majorant_summable (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ p * Real.exp (-Real.pi * a * ((n : ℝ) + 1)) := by
  have h : ‖Real.exp (-Real.pi * a)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) ha
  have hs := (summable_pow_mul_geometric_of_norm_lt_one p h).comp_injective
    (i := fun n : ℕ => n + 1) (by intro i j h; exact Nat.add_right_cancel h)
  apply hs.congr
  intro n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, ← Real.exp_nat_mul, mul_comm ((n : ℝ) + 1)]

private lemma norm_thetaTerm (p n : ℕ) (q : ℂ) :
    ‖thetaTerm p n q‖ = ((n : ℝ) + 1) ^ p *
      Real.exp (-Real.pi * q.re * ((n : ℝ) + 1) ^ 2) := by
  unfold thetaTerm
  have hc : (n : ℂ) + 1 = ((n : ℝ) + 1 : ℝ) := by push_cast; rfl
  rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.norm_exp]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 2
  ring

private lemma theta_bound (p n : ℕ) {q : ℂ} {a : ℝ} (ha : 0 < a) (hq : a ≤ q.re) :
    ‖thetaTerm p n q‖ ≤ ((n : ℝ) + 1) ^ p * Real.exp (-Real.pi * a * ((n : ℝ) + 1)) := by
  rw [norm_thetaTerm]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn : (0 : ℝ) ≤ n := by positivity
  have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : a * ((n : ℝ) + 1) ≤ q.re * ((n : ℝ) + 1) ^ 2 :=
    (mul_le_mul_of_nonneg_left h1 ha.le).trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
  calc
    -Real.pi * q.re * ((n : ℝ) + 1) ^ 2 = -Real.pi * (q.re * ((n : ℝ) + 1) ^ 2) := by ring
    _ ≤ -Real.pi * (a * ((n : ℝ) + 1)) := mul_le_mul_of_nonpos_left h2 (neg_nonpos.mpr Real.pi_pos.le)
    _ = _ := by ring

private lemma theta_summable (p : ℕ) {q : ℂ} (hq : 0 < q.re) :
    Summable (fun n => ‖thetaTerm p n q‖) :=
  (theta_majorant_summable p hq).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
    theta_bound p n hq le_rfl)

private lemma isOpen_halfPlane : IsOpen halfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma theta_diff (p : ℕ) : DifferentiableOn ℂ (thetaSum p) halfPlane := by
  apply SummableLocallyUniformlyOn.differentiableOn isOpen_halfPlane
  · apply summableLocallyUniformlyOn_of_of_forall_exists_nhds
    intro q hq
    change 0 < q.re at hq
    refine ⟨{w | q.re / 2 ≤ w.re}, ?_, ?_⟩
    · have hset : IsOpen {w : ℂ | q.re / 2 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      exact mem_of_superset (mem_nhdsWithin_of_mem_nhds (hset.mem_nhds (show q.re / 2 < q.re by linarith)))
        fun _ hw => (show q.re / 2 < _ from hw).le
    · exact (HasSumUniformlyOn.of_norm_le_summable (theta_majorant_summable p (half_pos hq))
        (s := {w : ℂ | q.re / 2 ≤ w.re})
        (fun n _ hw => theta_bound p n (half_pos hq) hw)).summableUniformlyOn
  · intro n q _
    unfold thetaTerm
    fun_prop

private lemma theta_period (p : ℕ) (q : ℂ) (m : ℕ) :
    thetaSum p (q + (2 * (m : ℂ)) * I) = thetaSum p q := by
  unfold thetaSum
  congr 1
  funext n
  unfold thetaTerm
  have he : -(Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (q + 2 * (m : ℂ) * I) =
      -(Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * q +
      ((-(m : ℤ) * ((n : ℤ) + 1) ^ 2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

-- The maximum modulus bound for the reciprocal on a disk preserves zero-freeness.
private lemma nonzero_of_uniform_limit {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hn : ∃ w ∈ U, f w ≠ 0)
    (hF : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K)
    (hz : ∀ K ⊆ U, IsCompact K →
      ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) K ∧ ∀ z ∈ K, F n z ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  intro z hzU hfz
  have ha := hf.analyticOnNhd hU
  have hpunct : ∀ᶠ w in 𝓝 z, w ≠ z → f w ≠ 0 := by
    have h := (ha z hzU).eventually_eq_zero_or_eventually_ne_zero
    rw [nhdsWithin, eventually_inf_principal] at h
    rcases h with he | he
    · obtain ⟨w, hw, hne⟩ := hn
      exact False.elim (hne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hzU he hw))
    · exact he
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hpunct.and (hU.mem_nhds hzU))
  let K := closedBall z (r / 2)
  have hsub : K ⊆ ball z r := closedBall_subset_ball (by linarith)
  have hKU : K ⊆ U := fun w hw => (hball w (hsub hw)).2
  have hr' : 0 < r / 2 := half_pos hr
  have hS : sphere z (r / 2) ⊆ K := sphere_subset_closedBall
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere z (r / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr'.le) (hf.continuousOn.mono (hS.trans hKU)).norm
  have hm : 0 < ‖f w‖ := norm_pos_iff.mpr
    ((hball w (hsub (hS hw))).1 (ne_of_mem_sphere hw hr'.ne'))
  have hclose := (Metric.tendstoUniformlyOn_iff.mp
    (hF K hKU (isCompact_closedBall _ _))) (‖f w‖ / 2) (half_pos hm)
  obtain ⟨n, ⟨hd, hne⟩, hdist⟩ :=
    ((hz K hKU (isCompact_closedBall _ _)).and hclose).exists
  have hs : ∀ x ∈ sphere z (r / 2), ‖(F n x)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    intro x hx
    have h₁ : ‖f w‖ ≤ ‖f x‖ := hmin hx
    have h₂ := hdist x (hS hx)
    rw [dist_eq_norm] at h₂
    have ht := norm_sub_norm_le (f x) (F n x)
    rw [norm_inv]
    apply (inv_le_inv₀ (norm_pos_iff.mpr (hne x (hS hx))) (half_pos hm)).mpr
    linarith
  have hinv := hd.inv hne
  have hdisk : DiffContOnCl ℂ (fun x => (F n x)⁻¹) (ball z (r / 2)) :=
    ⟨hinv.mono ball_subset_closedBall, by rw [closure_ball z hr'.ne']; exact hinv.continuousOn⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := z) (r := r / 2))
    hdisk (by simpa only [frontier_ball z hr'.ne'] using hs)
    (z := z) (subset_closure (mem_ball_self hr'))
  have hcenter := hdist z (mem_closedBall_self hr'.le)
  rw [hfz, dist_zero_left] at hcenter
  rw [norm_inv] at hmax
  exact (not_le_of_gt (inv_lt_inv₀ (half_pos hm)
    (norm_pos_iff.mpr (hne z (mem_closedBall_self hr'.le))) |>.mpr hcenter)) hmax

private lemma theta_line_term (n : ℕ) {r : ℝ} (hr : 0 < r) :
    thetaTerm 4 n ((-(Real.log r) / Real.pi : ℝ) + I) =
      (((n : ℝ) + 1) ^ 4 * (-r) ^ ((n + 1) ^ 2) : ℝ) := by
  let k := (n + 1) ^ 2
  have hk : (k : ℂ) = ((n : ℂ) + 1) ^ 2 := by simp [k]
  have hp : Complex.exp (-((Real.pi : ℂ) * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have he : Complex.exp ((Real.log r : ℝ) - (Real.pi : ℂ) * I) = (-r : ℝ) := by
    rw [sub_eq_add_neg, Complex.exp_add, hp, ← Complex.ofReal_exp, Real.exp_log hr]
    push_cast
    ring
  unfold thetaTerm
  rw [← hk, show -(Real.pi : ℂ) * (k : ℂ) * (↑(-Real.log r / Real.pi) + I) =
      (k : ℂ) * ((Real.log r : ℝ) - (Real.pi : ℂ) * I) by
        push_cast
        field_simp [Real.pi_pos.ne']; ring]
  rw [Complex.exp_nat_mul, he]
  push_cast
  rfl

private lemma theta_tail_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    |((n : ℝ) + 3 + 1) ^ 4 * (-r) ^ ((n + 3 + 1) ^ 2)| ≤
      (1 / 256 : ℝ) * (1 / 32) ^ n := by
  have hpow : (n : ℝ) + 4 ≤ 4 * 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith
  have he : 16 + 9 * n ≤ (n + 3 + 1) ^ 2 := by
    rw [show n + 3 + 1 = n + 4 by omega, add_sq]
    have hn : n ≤ n ^ 2 := by
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (show 0 ≤ (n : ℝ) + 3 + 1 by positivity),
    abs_neg, abs_of_nonneg hr]
  calc
    _ ≤ (4 * 2 ^ n : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (16 + 9 * n) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by linarith) _
      · exact (pow_le_pow_left₀ hr hr' _).trans
          (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) he)
      · positivity
      · positivity
    _ = _ := by
      simp only [mul_pow, pow_add, pow_mul]
      rw [← pow_mul, mul_comm n 4, pow_mul]
      calc
        _ = (4 ^ 4 * (1 / 2) ^ 16 : ℝ) * (((2 : ℝ) ^ 4) ^ n * ((1 / 2 : ℝ) ^ 9) ^ n) := by ring
        _ = _ := by rw [← mul_pow]; norm_num

-- On the line with imaginary part one, the terms are $k^4(-r)^{k^2}$.
private noncomputable def thetaLine (r : ℝ) : ℂ :=
  ((-Real.log r / Real.pi : ℝ) : ℂ) + I

private lemma thetaLine_mem {r : ℝ} (h : r ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    thetaLine r ∈ halfPlane := by
  change 0 < (thetaLine r).re
  simp [thetaLine]
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith [h.1]) (by linarith [h.2]))) Real.pi_pos

private lemma thetaLine_approx {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    ∃ v : ℝ, thetaSum 4 (thetaLine r) = (v : ℂ) ∧
      |v - ((-r) + 16 * r ^ 4 - 81 * r ^ 9)| ≤ 1 / 248 := by
  let a := fun n : ℕ => ((n : ℝ) + 1) ^ 4 * (-r) ^ ((n + 1) ^ 2)
  have ht := (summable_geometric_of_norm_lt_one (show ‖(1 / 32 : ℝ)‖ < 1 by norm_num)).mul_left
    (1 / 256 : ℝ)
  have hbound (n : ℕ) : ‖a (n + 3)‖ ≤ (1 / 256 : ℝ) * (1 / 32) ^ n := by
    simpa [a, Real.norm_eq_abs, Nat.cast_add] using theta_tail_bound n hr.le hr'
  have ht₁ : Summable (fun n => ‖a (n + 3)‖) :=
    ht.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have ha : Summable a := (summable_nat_add_iff 3).mp ht₁.of_norm
  refine ⟨∑' n, a n, ?_, ?_⟩
  · have hh := Complex.ofRealCLM.hasSum ha.hasSum
    unfold thetaSum
    simp_rw [thetaLine, theta_line_term _ hr]
    exact hh.tsum_eq
  · rw [← ha.sum_add_tsum_nat_add 3]
    have hfirst : ∑ i ∈ Finset.range 3, a i = -r + 16 * r ^ 4 - 81 * r ^ 9 := by
      norm_num [Finset.sum_range_succ, a]
      ring
    rw [hfirst, add_sub_cancel_left]
    calc
      _ = ‖∑' n, a (n + 3)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖a (n + 3)‖ := norm_tsum_le_tsum_norm ht₁
      _ ≤ ∑' n : ℕ, (1 / 256 : ℝ) * (1 / 32) ^ n := ht₁.tsum_le_tsum hbound ht
      _ = _ := by
        have h : ‖(1 / 32 : ℝ)‖ < 1 := by norm_num
        rw [(summable_geometric_of_norm_lt_one h).tsum_mul_left, tsum_geometric_of_norm_lt_one h]
        norm_num

private lemma theta_four_zero :
    ∃ q ∈ halfPlane, thetaSum 4 q = 0 := by
  let f := fun r => (thetaSum 4 (thetaLine r)).re
  have hf : ContinuousOn f (Icc (1 / 4) (1 / 2)) := by
    apply Complex.continuous_re.comp_continuousOn
    apply (theta_diff 4).continuousOn.comp _ (fun _ => thetaLine_mem)
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt Real.log r := Real.continuousAt_log (ne_of_gt (by linarith [hr.1]))
    exact ((Complex.continuous_ofReal.continuousAt.comp (hc.neg.div_const _)).add continuousAt_const)
  obtain ⟨v, hv, hve⟩ := thetaLine_approx (r := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨w, hw, hwe⟩ := thetaLine_approx (r := 1 / 2) (by norm_num) (by norm_num)
  have hl : f (1 / 4) < 0 := by
    change (thetaSum 4 (thetaLine (1 / 4))).re < 0
    rw [hv, Complex.ofReal_re]
    norm_num at hve
    linarith [(abs_le.mp hve).2]
  have hu : 0 < f (1 / 2) := by
    change 0 < (thetaSum 4 (thetaLine (1 / 2))).re
    rw [hw, Complex.ofReal_re]
    norm_num at hwe
    linarith [(abs_le.mp hwe).1]
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc (by norm_num) hf
    (show (0 : ℝ) ∈ Icc (f (1 / 4)) (f (1 / 2)) from ⟨hl.le, hu.le⟩)
  obtain ⟨u, hru, _⟩ := thetaLine_approx (by linarith [hr.1]) hr.2
  refine ⟨thetaLine r, thetaLine_mem hr, ?_⟩
  change (thetaSum 4 (thetaLine r)).re = 0 at hz
  rw [hru, Complex.ofReal_re] at hz
  simp [hru, hz]

private lemma theta_four_nontrivial : ∃ q ∈ halfPlane, thetaSum 4 q ≠ 0 := by
  obtain ⟨v, hv, hve⟩ := thetaLine_approx (r := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨_, thetaLine_mem (r := 1 / 4) (by norm_num), ?_⟩
  norm_num at hve
  rw [hv, Complex.ofReal_ne_zero]
  linarith [(abs_le.mp hve).2]

private noncomputable def phiComplex (z : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) ^ 2 * Complex.exp (9 * z) * thetaSum 4 (Complex.exp (4 * z)) -
  3 * (Real.pi : ℂ) * Complex.exp (5 * z) * thetaSum 2 (Complex.exp (4 * z))

private def strip : Set ℂ := {z | |z.im| < Real.pi / 8}
private def wedge : Set ℂ := {z | |z.im| < Real.pi / 8 ∧ |z.im| < z.re}

private lemma isOpen_strip : IsOpen strip :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private lemma isOpen_wedge : IsOpen wedge :=
  isOpen_strip.inter (isOpen_lt Complex.continuous_im.abs Complex.continuous_re)

private lemma convex_wedge : Convex ℝ wedge := by
  intro x hx y hy a b ha hb hab
  change |x.im| < Real.pi / 8 ∧ |x.im| < x.re at hx
  change |y.im| < Real.pi / 8 ∧ |y.im| < y.re at hy
  change |(a • x + b • y).im| < Real.pi / 8 ∧
    |(a • x + b • y).im| < (a • x + b • y).re
  simp only [Complex.add_im, Complex.smul_im, Complex.add_re, Complex.smul_re]
  have h := abs_add_le (a * x.im) (b * y.im)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
  simp only [smul_eq_mul]
  have hw (x y X Y : ℝ) (hx : x < X) (hy : y < Y) :
      a * x + b * y < a * X + b * Y := by
    rcases ha.eq_or_lt with hzero | hpos
    · have hp : 0 < b := by linarith
      nlinarith [mul_lt_mul_of_pos_left hy hp]
    · linarith [mul_lt_mul_of_pos_left hx hpos, mul_le_mul_of_nonneg_left hy.le hb]
  constructor
  · have hh := hw _ _ _ _ hx.1 hy.1
    rw [← add_mul, hab, one_mul] at hh
    exact h.trans_lt hh
  · exact h.trans_lt (hw _ _ _ _ hx.2 hy.2)

private lemma exp_four_re (z : ℂ) :
    (Complex.exp (4 * z)).re = Real.exp (4 * z.re) * Real.cos (4 * z.im) := by
  rw [Complex.exp_re]
  norm_num [Complex.mul_re, Complex.mul_im]

private lemma exp_four_mem {z : ℂ} (hz : z ∈ strip) :
    Complex.exp (4 * z) ∈ halfPlane := by
  change 0 < (Complex.exp (4 * z)).re
  rw [exp_four_re]
  apply mul_pos (Real.exp_pos _)
  have hz' := abs_lt.mp (show |z.im| < Real.pi / 8 from hz)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hz'.1], by linarith [hz'.2]⟩

private lemma phiComplex_diff : DifferentiableOn ℂ phiComplex strip := by
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp (4 * z)) := by fun_prop
  have h (p : ℕ) := (theta_diff p).comp he.differentiableOn (fun _ => exp_four_mem)
  unfold phiComplex
  apply DifferentiableOn.sub
  · exact (show Differentiable ℂ (fun z : ℂ => 2 * (Real.pi : ℂ)^2 * Complex.exp (9*z)) by
      fun_prop).differentiableOn.mul (h 4)
  · exact (show Differentiable ℂ (fun z : ℂ => 3 * (Real.pi : ℂ) * Complex.exp (5*z)) by
      fun_prop).differentiableOn.mul (h 2)

private lemma phi_eq (u : ℝ) : phiComplex (u : ℂ) = (phi u : ℂ) := by
  have hq : 0 < (Complex.exp (4 * (u : ℂ))).re := by
    rw [exp_four_re]
    simpa using Real.exp_pos (4 * u)
  unfold phiComplex thetaSum phi
  rw [← (theta_summable 4 hq).of_norm.tsum_mul_left,
    ← (theta_summable 2 hq).of_norm.tsum_mul_left,
    ← Summable.tsum_sub
      ((theta_summable 4 hq).of_norm.mul_left _)
      ((theta_summable 2 hq).of_norm.mul_left _)]
  have he (n : ℕ) :
      2 * (Real.pi : ℂ) ^ 2 * Complex.exp (9 * (u : ℂ)) *
          thetaTerm 4 n (Complex.exp (4 * (u : ℂ))) -
        3 * (Real.pi : ℂ) * Complex.exp (5 * (u : ℂ)) *
          thetaTerm 2 n (Complex.exp (4 * (u : ℂ))) =
      ((2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u) -
        3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u)) *
        Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)) : ℝ) := by
    unfold thetaTerm
    push_cast
    ring
  simp_rw [he]
  rw [Complex.ofReal_tsum]

private lemma theta_exp_bound (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, c ≤ q.re →
      ‖thetaSum p q‖ ≤ B * Real.exp (-Real.pi * q.re / 2) := by
  let a := fun n : ℕ => ((n : ℝ) + 1) ^ p * Real.exp (-Real.pi * (c / 2) * ((n : ℝ) + 1))
  have ha : Summable a := theta_majorant_summable p (half_pos hc)
  refine ⟨∑' n, a n, tsum_nonneg (fun _ => by dsimp [a]; positivity), fun q hq => ?_⟩
  have hqr : 0 < q.re := hc.trans_le hq
  rw [← ha.tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (theta_summable p hqr)).trans
    ((theta_summable p hqr).tsum_le_tsum (fun n => ?_) (ha.mul_right _))
  rw [norm_thetaTerm]
  dsimp [a]
  rw [mul_assoc (((n : ℝ) + 1) ^ p), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hk : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hk2 hqr.le
  have h₂ := mul_le_mul_of_nonneg_right hq (show 0 ≤ (n : ℝ) + 1 by positivity)
  have h₃ : q.re ≤ q.re * ((n : ℝ) + 1) := by simpa using mul_le_mul_of_nonneg_left hk hqr.le
  have h₄ : c / 2 * ((n : ℝ) + 1) + q.re / 2 ≤ q.re * ((n : ℝ) + 1) ^ 2 := by linarith
  calc
    _ = -Real.pi * (q.re * ((n : ℝ) + 1) ^ 2) := by ring
    _ ≤ -Real.pi * (c / 2 * ((n : ℝ) + 1) + q.re / 2) :=
      mul_le_mul_of_nonpos_left h₄ (neg_nonpos.mpr Real.pi_pos.le)
    _ = _ := by ring

private lemma phi_strip_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b < Real.pi / 8) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ b → ‖phiComplex z‖ ≤ M := by
  let c := Real.cos (4 * b)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨A, hA, hA'⟩ := theta_exp_bound 4 hc
  obtain ⟨B, hB, hB'⟩ := theta_exp_bound 2 hc
  let d := Real.pi * c / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let C := 2 * Real.pi ^ 2 * A + 3 * Real.pi * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C * (6 / d ^ 3), by positivity, fun z hx hy => ?_⟩
  let e := Real.exp (4 * z.re)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have hcos : c ≤ Real.cos (4 * z.im) := by
    rw [← Real.cos_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have hq : c * e ≤ (Complex.exp (4 * z)).re := by
    rw [exp_four_re, mul_comm c e]
    exact mul_le_mul_of_nonneg_left hcos (by dsimp [e]; positivity)
  have hq' : c ≤ (Complex.exp (4 * z)).re :=
    (by simpa using mul_le_mul_of_nonneg_left he hc.le :
      c ≤ c * e).trans hq
  have hE : Real.exp (-Real.pi * (Complex.exp (4 * z)).re / 2) ≤ Real.exp (-d * e) := by
    apply Real.exp_le_exp.mpr
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]
  have hpow (k : ℝ) (hk : k ≤ 12) : Real.exp (k * z.re) ≤ e ^ 3 := by
    dsimp [e]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith
  have hpoly : e ^ 3 * Real.exp (-d * e) ≤ 6 / d ^ 3 := by
    have h := Real.pow_div_factorial_le_exp (d * e) (by positivity) 3
    norm_num [mul_pow] at h
    apply (le_div_iff₀ (pow_pos hd 3)).mpr
    rw [show e ^ 3 * Real.exp (-d * e) * d ^ 3 =
      d ^ 3 * e ^ 3 * Real.exp (-d * e) by ring, neg_mul, Real.exp_neg]
    apply (mul_inv_le_iff₀ (Real.exp_pos _)).mpr
    linarith
  unfold phiComplex
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_exp]
  norm_num [Complex.mul_re]
  have h₄ := (hA' _ hq').trans (mul_le_mul_of_nonneg_left hE hA)
  have h₂ := (hB' _ hq').trans (mul_le_mul_of_nonneg_left hE hB)
  have hsum : 2 * Real.pi ^ 2 * Real.exp (9 * z.re) * ‖thetaSum 4 (Complex.exp (4 * z))‖ +
      3 * Real.pi * Real.exp (5 * z.re) * ‖thetaSum 2 (Complex.exp (4 * z))‖ ≤
      C * (e ^ 3 * Real.exp (-d * e)) := by
    calc
      _ ≤ 2 * Real.pi ^ 2 * e ^ 3 * (A * Real.exp (-d * e)) +
          3 * Real.pi * e ^ 3 * (B * Real.exp (-d * e)) := by
        gcongr
        · exact hpow 9 (by norm_num)
        · exact hpow 5 (by norm_num)
      _ = _ := by dsimp [C]; ring
  exact hsum.trans (mul_le_mul_of_nonneg_left hpoly hC)

private noncomputable def shiftQ (m : ℕ) (q : ℂ) : ℂ :=
  q + 2 * (m : ℂ) * I

private lemma shiftQ_re (m : ℕ) (q : ℂ) : (shiftQ m q).re = q.re := by
  simp [shiftQ, Complex.mul_re, Complex.mul_im]

private lemma shiftQ_im (m : ℕ) (q : ℂ) : (shiftQ m q).im = q.im + 2 * (m : ℝ) := by
  simp [shiftQ, Complex.mul_re, Complex.mul_im]

-- An imaginary translation leaves the theta sums fixed and suppresses the second moment.
private noncomputable def thetaTranslate (m : ℕ) (q : ℂ) : ℂ :=
  thetaSum 4 q - (3 / (2 * (Real.pi : ℂ))) * thetaSum 2 q / shiftQ m q

private lemma thetaTranslate_diff (m : ℕ) :
    DifferentiableOn ℂ (thetaTranslate m) halfPlane := by
  unfold thetaTranslate
  refine (theta_diff 4).sub (((theta_diff 2).const_mul _).div (by unfold shiftQ; fun_prop) ?_)
  intro q hq h0
  have hh : 0 < (shiftQ m q).re := by rwa [shiftQ_re]
  simp [h0] at hh

private lemma norm_shiftQ_large {K : Set ℂ} (hK : IsCompact K) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ q ∈ K, R < ‖shiftQ m q‖ := by
  obtain ⟨B, hB⟩ := hK.bddBelow_image Complex.continuous_im.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (R - B)
  filter_upwards [eventually_ge_atTop N] with m hm q hq
  have hq' := hB (mem_image_of_mem Complex.im hq)
  have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ m := by positivity
  have hh := (le_abs_self (shiftQ m q).im).trans (Complex.abs_im_le_norm _)
  rw [shiftQ_im] at hh
  linarith

private lemma thetaTranslate_limit {K : Set ℂ} (hK : K ⊆ halfPlane) (hc : IsCompact K) :
    TendstoUniformlyOn thetaTranslate (thetaSum 4) atTop K := by
  have hcont : ContinuousOn (fun q => ‖(3 / (2 * (Real.pi : ℂ))) * thetaSum 2 q‖) K :=
    (continuousOn_const.mul ((theta_diff 2).continuousOn.mono hK)).norm
  obtain ⟨B, hB⟩ := hc.bddAbove_image hcont
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [norm_shiftQ_large hc (max 1 (B / ε))] with m hm q hq
  have hpos : 0 < ‖shiftQ m q‖ := by linarith [le_max_left (1 : ℝ) (B / ε), hm q hq]
  rw [dist_eq_norm, thetaTranslate, sub_sub_cancel, norm_div, div_lt_iff₀ hpos]
  apply (hB (mem_image_of_mem _ hq)).trans_lt
  have hh := lt_of_le_of_lt (le_max_right (1 : ℝ) (B / ε)) (hm q hq)
  rw [div_lt_iff₀ hε] at hh
  simpa [mul_comm] using hh

private lemma logQuot_mem {q : ℂ} (hq : q ∈ halfPlane) (hn : Real.exp 2 < ‖q‖) :
    Complex.log q / 4 ∈ wedge := by
  have hre : 0 < q.re := hq
  have ha : |q.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hl : 2 < Real.log ‖q‖ := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hn)).mpr hn
  have hlog : Complex.log q / 4 = (1 / 4 : ℝ) • Complex.log q := by
    rw [Complex.real_smul]
    push_cast
    ring
  change |(Complex.log q / 4).im| < Real.pi / 8 ∧
    |(Complex.log q / 4).im| < (Complex.log q / 4).re
  rw [hlog, Complex.smul_im, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    Complex.log_im, Complex.log_re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  constructor <;> linarith [Real.pi_lt_four]

private lemma phiComplex_shift (m : ℕ) {q : ℂ} (hq : q ∈ halfPlane) :
    phiComplex (Complex.log (shiftQ m q) / 4) =
    (2 * (Real.pi : ℂ) ^ 2 * Complex.exp (9 * (Complex.log (shiftQ m q) / 4))) *
      thetaTranslate m q := by
  let Q := shiftQ m q
  let z := Complex.log Q / 4
  have hQ : Q ≠ 0 := by
    have hh : 0 < Q.re := by rw [show Q.re = q.re from shiftQ_re m q]; exact hq
    intro he
    simp [he] at hh
  have he : Complex.exp (4 * z) = Q := by
    rw [show 4 * z = Complex.log Q by dsimp [z]; ring, Complex.exp_log hQ]
  have he' : Complex.exp (9 * z) = Complex.exp (5 * z) * Q := by
    rw [show 9 * z = 5 * z + 4 * z by ring, Complex.exp_add, he]
  change phiComplex z = _ * thetaTranslate m q
  unfold phiComplex thetaTranslate
  rw [he, he']
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  dsimp only [Q]
  rw [show thetaSum 4 (shiftQ m q) = thetaSum 4 q from theta_period 4 q m,
    show thetaSum 2 (shiftQ m q) = thetaSum 2 q from theta_period 2 q m]
  have hQ' : shiftQ m q ≠ 0 := hQ
  field_simp [hQ', hp]

private lemma phiComplex_zero : ∃ z ∈ wedge, phiComplex z = 0 := by
  by_contra! h
  have hconv : Convex ℝ halfPlane := by
    intro x hx y hy a b ha hb hab
    change 0 < x.re at hx
    change 0 < y.re at hy
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rcases ha.eq_or_lt with he | hp
    · have hb' : b = 1 := by linarith
      simpa [← he, hb'] using hy
    · positivity
  obtain ⟨q, hq, hz⟩ := theta_four_zero
  apply nonzero_of_uniform_limit isOpen_halfPlane hconv.isPreconnected (theta_diff 4)
    theta_four_nontrivial (fun _ => thetaTranslate_limit) _ q hq hz
  intro K hK hc
  filter_upwards [norm_shiftQ_large hc (Real.exp 2)] with m hm
  refine ⟨(thetaTranslate_diff m).mono hK, fun q hq' he => ?_⟩
  have hmem : shiftQ m q ∈ halfPlane := by
    change 0 < (shiftQ m q).re
    rw [shiftQ_re]
    exact hK hq'
  apply h _ (logQuot_mem hmem (hm q hq'))
  rw [phiComplex_shift m (hK hq'), he, mul_zero]

private lemma phiComplex_nontrivial : ∃ z ∈ wedge, phiComplex z ≠ 0 := by
  obtain ⟨q, hq, hne⟩ := theta_four_nontrivial
  have hK : ({q} : Set ℂ) ⊆ halfPlane := singleton_subset_iff.mpr hq
  have hlim := (thetaTranslate_limit hK isCompact_singleton).tendsto_at (mem_singleton q)
  obtain ⟨m, hm, hq'⟩ := ((norm_shiftQ_large (isCompact_singleton (x := q)) (Real.exp 2)).and
    (hlim.eventually_ne hne)).exists
  have hmem : shiftQ m q ∈ halfPlane := by
    change 0 < (shiftQ m q).re
    rw [shiftQ_re]
    exact hq
  refine ⟨_, logQuot_mem hmem (hm q (mem_singleton q)), ?_⟩
  rw [phiComplex_shift m hq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (by exact_mod_cast Real.pi_pos.ne'))) (Complex.exp_ne_zero _)) hq'

private noncomputable def gauss (T : ℝ) (w u : ℂ) : ℂ :=
  Complex.exp (-(T : ℂ) * (u - w) ^ 2)

private lemma norm_gauss (T : ℝ) (w u : ℂ) :
    ‖gauss T w u‖ = Real.exp (T * ((u.im - w.im) ^ 2 - (u.re - w.re) ^ 2)) := by
  rw [gauss, Complex.norm_exp, pow_two]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero, Complex.sub_re, Complex.sub_im]
  congr 1
  ring

private lemma horizontal_mem_strip {b u : ℝ} (hb : |b| < Real.pi / 8) :
    (u : ℂ) + (b : ℂ) * I ∈ strip := by
  change |((u : ℂ) + (b : ℂ) * I).im| < Real.pi / 8
  simpa [Complex.mul_im] using hb

private lemma horizontal_continuous {b : ℝ} (hb : |b| < Real.pi / 8) :
    Continuous (fun u : ℝ => phiComplex ((u : ℂ) + (b : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have h : Continuous (fun x : ℝ => (x : ℂ) + (b : ℂ) * I) := by fun_prop
  have hh : ContinuousAt phiComplex ((u : ℂ) + (b : ℂ) * I) :=
    phiComplex_diff.continuousOn.continuousAt
      (isOpen_strip.mem_nhds (horizontal_mem_strip (u := u) hb))
  exact hh.comp (f := fun x : ℝ => (x : ℂ) + (b : ℂ) * I) h.continuousAt

private lemma gauss_horizontal_bound {T R b : ℝ} (hT : 0 ≤ T) (hb : |b| ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ R) (u : ℝ) :
    ‖gauss T w ((u : ℂ) + (b : ℂ) * I)‖ ≤
      Real.exp (5 * T * R ^ 2) * Real.exp (-(T / 2) * u ^ 2) := by
  rw [norm_gauss, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.add_re,
    Complex.mul_re, sub_zero]
  have hre : |w.re| ≤ R := (Complex.abs_re_le_norm _).trans hw
  have him : |w.im| ≤ R := (Complex.abs_im_le_norm _).trans hw
  have h₁ : (w.re)^2 ≤ R^2 := sq_le_sq.mpr (hre.trans (le_abs_self _))
  have hi : |b - w.im| ≤ 2 * R := by linarith [abs_sub b w.im]
  have h₂ : (b - w.im)^2 ≤ (2 * R)^2 := sq_le_sq.mpr (hi.trans (le_abs_self _))
  have h₃ : (b - w.im)^2 - (u - w.re)^2 ≤ 5 * R^2 - u^2 / 2 := by
    nlinarith [sq_nonneg (u - 2 * w.re)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hT
  linarith

private lemma gauss_phi_integrable {T : ℝ} (hT : 0 < T) (w : ℂ) {b : ℝ}
    (hb : |b| < Real.pi / 8) :
    IntegrableOn (fun u : ℝ => gauss T w ((u : ℂ) + (b : ℂ) * I) *
      phiComplex ((u : ℂ) + (b : ℂ) * I)) (Ioi 0) := by
  obtain ⟨M, hM, hh⟩ := phi_strip_bound (abs_nonneg b) hb
  let R := max ‖w‖ |b|
  have hc : Continuous (fun u : ℝ => gauss T w ((u : ℂ) + (b : ℂ) * I)) := by
    unfold gauss
    fun_prop
  refine (((integrable_exp_neg_mul_sq (show 0 < T / 2 by positivity)).const_mul
    (M * Real.exp (5 * T * R ^ 2))).mono_measure Measure.restrict_le_self).mono'
    (hc.mul (horizontal_continuous hb)).aestronglyMeasurable ?_
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards with u hu
  change 0 < u at hu
  rw [norm_mul]
  have h₁ := gauss_horizontal_bound hT.le (le_max_right ‖w‖ |b|) (le_max_left ‖w‖ |b|) u
  have h₂ : ‖phiComplex ((u : ℂ) + (b : ℂ) * I)‖ ≤ M := by
    exact hh _ (by simpa [Complex.mul_re] using hu.le) (by simp [Complex.mul_im])
  calc
    _ ≤ (Real.exp (5 * T * R ^ 2) * Real.exp (-(T / 2) * u ^ 2)) * M :=
      mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma gauss_integral_diff {T : ℝ} (hT : 0 < T) :
    Differentiable ℂ (fun w : ℂ =>
      ∫ u in Ioi (0 : ℝ), gauss T w (u : ℂ) * phiComplex (u : ℂ)) := by
  intro w
  let R := ‖w‖ + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp : (0 : ℝ) < Real.pi / 8 := by positivity
  obtain ⟨M, hM, hphi⟩ := phi_strip_bound (b := 0) le_rfl hp
  let F := fun (z : ℂ) (u : ℝ) => gauss T z (u : ℂ) * phiComplex (u : ℂ)
  let F' := fun (z : ℂ) (u : ℝ) => gauss T z (u : ℂ) *
    ((2 * (T : ℂ)) * ((u : ℂ) - z)) * phiComplex (u : ℂ)
  let B := fun u : ℝ => (2 * T * M * Real.exp (5 * T * R ^ 2)) *
    ((u + R) * Real.exp (-(T / 2) * u ^ 2))
  have hbi : IntegrableOn B (Ioi 0) := by
    have hg := integrable_exp_neg_mul_sq (show 0 < T / 2 by positivity)
    have hgu := integrable_mul_exp_neg_mul_sq (show 0 < T / 2 by positivity)
    have hh := ((hgu.add (hg.const_mul R)).const_mul (2 * T * M * Real.exp (5 * T * R ^ 2)))
    apply (hh.mono_measure Measure.restrict_le_self).congr
    filter_upwards with u
    dsimp [B]
    ring
  have hc : Continuous (fun u : ℝ => phiComplex (u : ℂ)) := by
    simpa using horizontal_continuous (b := 0) (by simpa using hp)
  have hcF (z : ℂ) : Continuous (F z) := by
    dsimp [F, gauss]
    fun_prop
  have hcF' (z : ℂ) : Continuous (F' z) := by
    dsimp [F', gauss]
    fun_prop
  have hi : IntegrableOn (F w) (Ioi 0) := by
    simpa [F] using gauss_phi_integrable hT w (b := 0) (by simpa using hp)
  have hbd : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ ball w 1, ‖F' z u‖ ≤ B u := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with u hu z hz
    change 0 < u at hu
    have hz' : ‖z‖ ≤ R := by
      have hh := mem_ball.mp hz
      rw [dist_eq_norm] at hh
      have h := norm_add_le (z - w) w
      rw [sub_add_cancel] at h
      dsimp [R]
      linarith
    have h₁ : ‖gauss T z (u : ℂ)‖ ≤
        Real.exp (5 * T * R ^ 2) * Real.exp (-(T / 2) * u ^ 2) := by
      simpa using gauss_horizontal_bound hT.le (b := 0) (by simpa using hR) hz' u
    have h₂ : ‖(u : ℂ) - z‖ ≤ u + R := by
      refine (norm_sub_le _ _).trans ?_
      simpa [Real.norm_eq_abs, abs_of_nonneg hu.le] using add_le_add_left hz' u
    have h₃ : ‖phiComplex (u : ℂ)‖ ≤ M := hphi _ (by simpa using hu.le) (by simp)
    dsimp [F', B]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    calc
      _ ≤ (Real.exp (5 * T * R ^ 2) * Real.exp (-(T / 2) * u ^ 2)) *
          (2 * T * (u + R)) * M := by gcongr
      _ = _ := by ring
  have hder : ∀ᵐ u : ℝ ∂volume.restrict (Ioi 0), ∀ z ∈ ball w 1,
      HasDerivAt (fun z => F z u) (F' z u) z := by
    filter_upwards with u z hz
    have h := (((hasDerivAt_const z (u : ℂ)).sub (hasDerivAt_id z)).pow 2).const_mul (-(T : ℂ))
    convert h.cexp.mul_const (phiComplex (u : ℂ)) using 1 <;> first | rfl | (try dsimp [F, F', gauss]); ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds _ zero_lt_one) (.of_forall fun z => (hcF z).aestronglyMeasurable)
    hi (hcF' w).aestronglyMeasurable hbd hbi hder).2.differentiableAt

private lemma abs_le_of_mem_uIcc_zero {x b : ℝ} (hx : x ∈ uIcc 0 b) :
    |x| ≤ |b| ∧ |x - b| ≤ |b| := by
  rcases le_total 0 b with hb | hb
  · rw [uIcc_of_le hb] at hx
    rw [abs_of_nonneg hx.1, abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    exact ⟨hx.2, by linarith [hx.1]⟩
  · rw [uIcc_comm, uIcc_of_le hb] at hx
    rw [abs_of_nonpos hx.2, abs_of_nonpos hb, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    constructor <;> linarith [hx.1, hx.2]

private noncomputable def gaussSide (T : ℝ) (w : ℂ) (R : ℝ) : ℂ :=
  ∫ y : ℝ in 0..w.im, gauss T w ((R : ℂ) + (y : ℂ) * I) *
    phiComplex ((R : ℂ) + (y : ℂ) * I)

private lemma gaussSide_bound {T : ℝ} (hT : 0 ≤ T) {w : ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hphi : ∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ |w.im| → ‖phiComplex z‖ ≤ M) :
    ‖gaussSide T w R‖ ≤
      M * Real.exp (T * (w.im ^ 2 - (R - w.re) ^ 2)) * |w.im| := by
  unfold gaussSide
  suffices hh : ‖∫ y : ℝ in 0..w.im, gauss T w ((R : ℂ) + (y : ℂ) * I) *
      phiComplex ((R : ℂ) + (y : ℂ) * I)‖ ≤
      M * Real.exp (T * (w.im ^ 2 - (R - w.re) ^ 2)) * |w.im - 0| by simpa using hh
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have h := abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)
  rw [norm_mul, norm_gauss]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.add_re, Complex.mul_re, sub_zero]
  rw [mul_comm M]
  apply mul_le_mul _ (hphi _ (by simpa [Complex.mul_re] using hR)
    (by simpa [Complex.mul_im] using h.1)) (norm_nonneg _) (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (sq_le_sq.mpr (by simpa only [abs_abs] using h.2)) _) hT

-- Shift the Gaussian integral to the horizontal line through its center.
private lemma gauss_contour {T : ℝ} (hT : 0 < T) {w : ℂ} (hw : w ∈ strip) :
    (∫ u in Ioi (0 : ℝ), gauss T w (u : ℂ) * phiComplex (u : ℂ)) =
    (∫ u in Ioi (0 : ℝ), gauss T w ((u : ℂ) + (w.im : ℂ) * I) *
      phiComplex ((u : ℂ) + (w.im : ℂ) * I)) + I * gaussSide T w 0 := by
  let f := fun z : ℂ => gauss T w z * phiComplex z
  have hd : DifferentiableOn ℂ f strip :=
    (show Differentiable ℂ (gauss T w) by unfold gauss; fun_prop).differentiableOn.mul
      phiComplex_diff
  have hc (R : ℝ) :
      (∫ x : ℝ in 0..R, f (x : ℂ)) =
      (∫ x : ℝ in 0..R, f ((x : ℂ) + (w.im : ℂ) * I)) -
        I * gaussSide T w R + I * gaussSide T w 0 := by
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (0 : ℂ) (⟨R, w.im⟩ : ℂ) (hd.mono (by
        intro z hz
        exact lt_of_le_of_lt (abs_le_of_mem_uIcc_zero hz.2).1 hw))
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul,
      add_zero, zero_add, smul_eq_mul] at hh
    have hr : (∫ y : ℝ in 0..w.im, f ((0 : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in 0..w.im, f ((y : ℂ) * I) := by simp
    rw [← hr] at hh
    change _ - _ + I * gaussSide T w R - I * gaussSide T w 0 = 0 at hh
    linear_combination hh
  have hb : |w.im| < Real.pi / 8 := hw
  obtain ⟨M, _, hphi⟩ := phi_strip_bound (abs_nonneg w.im) hb
  have hd' : Tendsto (fun R : ℝ => gaussSide T w R) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh : Tendsto (fun R : ℝ => R - w.re) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-w.re) tendsto_id
    have hs : Tendsto (fun R : ℝ => (R - w.re) ^ 2) atTop atTop := by
      simpa only [pow_two] using hh.atTop_mul_atTop₀ hh
    have ht : Tendsto (fun R : ℝ => T * (w.im ^ 2 - (R - w.re) ^ 2)) atTop atBot := by
      have hh' := (tendsto_atTop_add_const_right atTop (-(w.im ^ 2)) hs).const_mul_atTop hT
      exact (tendsto_neg_atTop_atBot.comp hh').congr (fun R => by dsimp; ring)
    have hlim := ((Real.tendsto_exp_atBot.comp ht).const_mul M).mul_const |w.im|
    simp only [mul_zero, zero_mul] at hlim
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using
        gaussSide_bound hT.le hR hphi) hlim
  have hl := intervalIntegral_tendsto_integral_Ioi 0
    (show IntegrableOn (fun u : ℝ => f (u : ℂ)) (Ioi 0) by
      simpa [f] using gauss_phi_integrable hT w (b := 0) (by simpa using
        (show (0 : ℝ) < Real.pi / 8 by positivity))) tendsto_id
  have hr := intervalIntegral_tendsto_integral_Ioi 0
    (show IntegrableOn (fun u : ℝ => f ((u : ℂ) + (w.im : ℂ) * I)) (Ioi 0) from
      gauss_phi_integrable hT w hb) tendsto_id
  have hlim := (hr.sub (hd'.const_mul I)).add_const (I * gaussSide T w 0)
  rw [mul_zero, sub_zero] at hlim
  exact tendsto_nhds_unique hl (hlim.congr fun R => (hc R).symm)

private noncomputable def rate (n : ℕ) : ℝ := (n : ℝ) + 1

private lemma rate_ge_one (n : ℕ) : 1 ≤ rate n := by
  dsimp [rate]
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma rate_pos (n : ℕ) : 0 < rate n := zero_lt_one.trans_le (rate_ge_one n)

private lemma rate_atTop : Tendsto rate atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private lemma rate_exp_limit {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => rate n * Real.exp (-(rate n ^ 2) * δ)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (rate_atTop.const_mul_atTop hd)).const_mul δ⁻¹
  simp only [Function.comp_apply, pow_one, mul_zero] at h
  have hl : Tendsto (fun n => rate n * Real.exp (-(δ * rate n))) atTop (𝓝 0) :=
    h.congr (fun n => by
      change δ⁻¹ * (δ * rate n * Real.exp (-(δ * rate n))) = _
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul])
  apply squeeze_zero' (.of_forall fun n => mul_nonneg (rate_pos n).le (Real.exp_pos _).le) _ hl
  filter_upwards with n
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (rate_pos n).le
  have hh := mul_le_mul_of_nonneg_right (rate_ge_one n) (rate_pos n).le
  have h₂ : rate n ≤ rate n ^ 2 := by simpa [pow_two] using hh
  nlinarith [mul_le_mul_of_nonneg_right h₂ hd.le]

private noncomputable def rayKernel (b u : ℝ) : ℂ :=
  phiComplex ((u : ℂ) + (b : ℂ) * I)

private noncomputable def scaledPoint (n : ℕ) (w : ℂ) (v : ℝ) : ℝ := v / rate n + w.re

private noncomputable def shiftedIntegrand (n : ℕ) (w : ℂ) (v : ℝ) : ℂ :=
  (Real.exp (-v ^ 2) : ℂ) *
    ((Ioi (0 : ℝ)).indicator (rayKernel w.im) (scaledPoint n w v))

private lemma scaled_gauss (n : ℕ) (w : ℂ) (v : ℝ) :
    gauss (rate n ^ 2) w ((scaledPoint n w v : ℂ) + (w.im : ℂ) * I) =
      (Real.exp (-v ^ 2) : ℂ) := by
  have hz : (scaledPoint n w v : ℂ) + (w.im : ℂ) * I - w = ((v / rate n : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [scaledPoint, Complex.mul_re, Complex.mul_im]
  unfold gauss
  rw [hz, Complex.ofReal_exp]
  apply congrArg Complex.exp
  have hh : -(rate n ^ 2) * (v / rate n) ^ 2 = -v ^ 2 := by
    field_simp [(rate_pos n).ne']
  exact_mod_cast hh

-- On the shifted contour, the real change of variables gives the fixed Gaussian.
private lemma shifted_change_variables (n : ℕ) (w : ℂ) :
    (rate n : ℂ) * (∫ u in Ioi (0 : ℝ), gauss (rate n ^ 2) w ((u : ℂ) + (w.im : ℂ) * I) *
      rayKernel w.im u) = ∫ v : ℝ, shiftedIntegrand n w v := by
  let f := (Ioi (0 : ℝ)).indicator
    (fun u : ℝ => gauss (rate n ^ 2) w ((u : ℂ) + (w.im : ℂ) * I) * rayKernel w.im u)
  have he (v : ℝ) : shiftedIntegrand n w v = f ((rate n)⁻¹ * v + w.re) := by
    have h : (rate n)⁻¹ * v + w.re = scaledPoint n w v := by
      unfold scaledPoint
      rw [div_eq_mul_inv, mul_comm v]
    rw [h]
    by_cases hz : scaledPoint n w v ∈ Ioi (0 : ℝ)
    · simp [shiftedIntegrand, f, hz, scaled_gauss]
    · simp [shiftedIntegrand, f, hz]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun x : ℝ => f (x + w.re)),
    inv_inv, abs_of_pos (rate_pos n), integral_add_right_eq_self, Complex.real_smul]
  rw [show (∫ y : ℝ, f y) = _ from integral_indicator measurableSet_Ioi]

private lemma shifted_limit {w₀ : ℂ} (hw₀ : w₀ ∈ wedge) :
    Tendsto (fun p : ℕ × ℂ => ∫ v : ℝ, shiftedIntegrand p.1 p.2 v)
      (atTop ×ˢ 𝓝 w₀) (𝓝 ((Real.sqrt Real.pi : ℂ) * phiComplex w₀)) := by
  let b := (|w₀.im| + Real.pi / 8) / 2
  have hwell : |w₀.im| < Real.pi / 8 := hw₀.1
  have hb₀ : |w₀.im| < b := by dsimp [b]; linarith
  have hb : 0 ≤ b := (abs_nonneg _).trans hb₀.le
  have hb' : b < Real.pi / 8 := by dsimp [b]; linarith
  obtain ⟨M, hM, hphi⟩ := phi_strip_bound hb hb'
  have hwend : Tendsto Prod.snd (atTop ×ˢ 𝓝 w₀ : Filter (ℕ × ℂ)) (𝓝 w₀) := tendsto_snd
  have hn : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 w₀, |p.2.im| < b :=
    ((continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.comp hwend).eventually
      (Iio_mem_nhds hb₀)
  have hrate : Tendsto (fun p : ℕ × ℂ => rate p.1) (atTop ×ˢ 𝓝 w₀) atTop :=
    rate_atTop.comp tendsto_fst
  have hpt (v : ℝ) : Tendsto (fun p : ℕ × ℂ => scaledPoint p.1 p.2 v)
      (atTop ×ˢ 𝓝 w₀) (𝓝 w₀.re) := by
    have h := ((hrate.inv_tendsto_atTop.const_mul v).add
      (Complex.continuous_re.continuousAt.tendsto.comp hwend))
    simpa [scaledPoint, div_eq_mul_inv] using h
  have heq : (∫ v : ℝ, (Real.exp (-v ^ 2) : ℂ) * phiComplex w₀) =
      (Real.sqrt Real.pi : ℂ) * phiComplex w₀ := by
    rw [integral_mul_const, integral_complex_ofReal]
    congr 2
    simpa using integral_gaussian 1
  rw [← heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun v => M * Real.exp (-v^2))
  · filter_upwards [hn] with p hp
    have hh : |p.2.im| < Real.pi / 8 := hp.trans hb'
    have hc : Continuous (rayKernel p.2.im) := horizontal_continuous hh
    exact ((by fun_prop : Continuous (fun v : ℝ => (Real.exp (-v^2) : ℂ))).measurable.mul
      ((hc.measurable.indicator measurableSet_Ioi).comp (by unfold scaledPoint; fun_prop))).aestronglyMeasurable
  · filter_upwards [hn] with p hp
    filter_upwards with v
    unfold shiftedIntegrand
    by_cases hh : scaledPoint p.1 p.2 v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm M]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hphi _ (by simpa [Complex.mul_re] using (show 0 < scaledPoint p.1 p.2 v from hh).le)
        (by simpa [Complex.mul_im] using hp.le)
    · simp [indicator_of_notMem hh, mul_nonneg hM (Real.exp_pos _).le]
  · simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul M
  · filter_upwards with v
    have hpos : 0 < w₀.re := (abs_nonneg _).trans_lt hw₀.2
    have hpos' := (hpt v).eventually (Ioi_mem_nhds hpos)
    have hcomplex : Tendsto (fun p : ℕ × ℂ => (scaledPoint p.1 p.2 v : ℂ) + (p.2.im : ℂ) * I)
        (atTop ×ˢ 𝓝 w₀) (𝓝 w₀) := by
      have hh := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hpt v)).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Complex.continuous_im.continuousAt.tendsto.comp hwend)).mul_const I)
      simpa only [Complex.re_add_im, Function.comp_apply] using hh
    have hc := phiComplex_diff.continuousOn.continuousAt (isOpen_strip.mem_nhds hw₀.1)
    apply ((hc.tendsto.comp hcomplex).const_mul (Real.exp (-v ^ 2) : ℂ)).congr'
    filter_upwards [hpos'] with p hp
    simp [shiftedIntegrand, rayKernel, indicator_of_mem (show scaledPoint p.1 p.2 v ∈ Ioi 0 from hp)]

private lemma wedge_real_pos {w : ℂ} (hw : w ∈ wedge) : 0 < w.re :=
  (abs_nonneg _).trans_lt hw.2

private lemma wedge_gap {w : ℂ} (hw : w ∈ wedge) : 0 < w.re ^ 2 - w.im ^ 2 := by
  have hh : w.im ^ 2 < w.re ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos (wedge_real_pos hw)]; exact hw.2)
  linarith

private lemma gap_eventually {w₀ : ℂ} (hw₀ : w₀ ∈ wedge) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 w₀, w ∈ wedge ∧ δ < w.re ^ 2 - w.im ^ 2 := by
  let δ := (w₀.re ^ 2 - w₀.im ^ 2) / 2
  have h : 0 < w₀.re ^ 2 - w₀.im ^ 2 := wedge_gap hw₀
  have hw : ∀ᶠ w in 𝓝 w₀, w ∈ wedge := isOpen_wedge.mem_nhds hw₀
  refine ⟨δ, half_pos h, hw.and ?_⟩
  have hc : Continuous (fun w : ℂ => w.re ^ 2 - w.im ^ 2) := by fun_prop
  exact hc.continuousAt.tendsto.eventually (Ioi_mem_nhds (show δ < _ by dsimp [δ]; linarith))

private lemma side_limit {w₀ : ℂ} (hw₀ : w₀ ∈ wedge) :
    Tendsto (fun p : ℕ × ℂ => (rate p.1 : ℂ) * gaussSide (rate p.1 ^ 2) p.2 0)
      (atTop ×ˢ 𝓝 w₀) (𝓝 0) := by
  obtain ⟨δ, hδ, hw⟩ := gap_eventually hw₀
  let b := (|w₀.im| + Real.pi / 8) / 2
  have hwell : |w₀.im| < Real.pi / 8 := hw₀.1
  have hb₀ : |w₀.im| < b := by dsimp [b]; linarith
  have hb : 0 ≤ b := (abs_nonneg _).trans hb₀.le
  have hb' : b < Real.pi / 8 := by dsimp [b]; linarith
  obtain ⟨M, _, hphi⟩ := phi_strip_bound hb hb'
  have hn : ∀ᶠ w in 𝓝 w₀, |w.im| < b :=
    (continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.eventually (Iio_mem_nhds hb₀)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hl := (((rate_exp_limit hδ).comp
    (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 w₀) atTop)).const_mul (M * b))
  rw [mul_zero] at hl
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [tendsto_snd.eventually (hw.and hn)] with p hp
  have hh := gaussSide_bound (T := rate p.1 ^ 2) (sq_nonneg _) (w := p.2) (R := 0)
    le_rfl (fun z hz hi => hphi z hz (hi.trans hp.2.le))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rate_pos _)]
  rw [zero_sub, neg_sq] at hh
  have he : Real.exp (rate p.1 ^ 2 * (p.2.im ^ 2 - p.2.re ^ 2)) ≤
      Real.exp (-(rate p.1 ^ 2) * δ) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hp.1.2.le (sq_nonneg (rate p.1))]
  calc
    _ ≤ rate p.1 * (M * Real.exp (-(rate p.1 ^ 2) * δ) * b) := by
      apply mul_le_mul_of_nonneg_left (hh.trans _) (rate_pos _).le
      gcongr
      exact hp.2.le
    _ = _ := by dsimp only [Function.comp_apply]; ring

private lemma reflected_limit {w₀ : ℂ} (hw₀ : w₀ ∈ wedge) :
    Tendsto (fun p : ℕ × ℂ => (rate p.1 : ℂ) *
      (∫ u in Ioi (0 : ℝ), gauss (rate p.1 ^ 2) (-p.2) (u : ℂ) * phiComplex (u : ℂ)))
      (atTop ×ˢ 𝓝 w₀) (𝓝 0) := by
  obtain ⟨δ, hδ, hw⟩ := gap_eventually hw₀
  obtain ⟨M, hM, hphi⟩ := phi_strip_bound (b := 0) le_rfl (by positivity)
  let C := ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)
  have hc : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one).integrableOn
  have hl := (((rate_exp_limit hδ).comp
    (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 w₀) atTop)).const_mul (M * C))
  rw [mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [tendsto_snd.eventually hw] with p hp
  let T := rate p.1 ^ 2
  have hT : 1 ≤ T := by simpa [T] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (rate_ge_one p.1) 2
  have hq : ‖∫ u in Ioi (0 : ℝ), gauss T (-p.2) (u : ℂ) * phiComplex (u : ℂ)‖ ≤
      (M * Real.exp (-T * δ)) * C := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hc.const_mul _)
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with u hu
    change 0 < u at hu
    rw [norm_mul, norm_gauss]
    simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.neg_im, Complex.neg_re, sub_neg_eq_add,
      zero_add]
    have he : Real.exp (T * (p.2.im ^ 2 - (u + p.2.re) ^ 2)) ≤
        Real.exp (-T * δ) * Real.exp (-u ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha := wedge_real_pos hp.1
      have hh : p.2.im ^ 2 - (u + p.2.re) ^ 2 ≤ -δ - u ^ 2 := by
        nlinarith [hp.2, mul_nonneg hu.le ha.le]
      have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg (rate p.1))
      have h₂ := mul_le_mul_of_nonneg_right hT (sq_nonneg u)
      change T * _ ≤ T * _ at h₁
      linarith
    calc
      _ ≤ (Real.exp (-T * δ) * Real.exp (-u ^ 2)) * M :=
        mul_le_mul he (hphi _ (by simpa using hu.le) (by simp)) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rate_pos _)]
  exact (mul_le_mul_of_nonneg_left hq (rate_pos _).le).trans_eq (by dsimp [T]; ring)

private noncomputable def gaussPair (n : ℕ) (w : ℂ) : ℂ :=
  (rate n : ℂ) *
    ((∫ u in Ioi (0 : ℝ), gauss (rate n ^ 2) w (u : ℂ) * phiComplex (u : ℂ)) +
      (∫ u in Ioi (0 : ℝ), gauss (rate n ^ 2) (-w) (u : ℂ) * phiComplex (u : ℂ)))

private lemma gaussPair_diff (n : ℕ) : Differentiable ℂ (gaussPair n) := by
  have h := gauss_integral_diff (pow_pos (rate_pos n) 2)
  exact (h.add (h.comp differentiable_neg)).const_mul _

private lemma gaussPair_limit :
    TendstoLocallyUniformlyOn gaussPair
      (fun w => (Real.sqrt Real.pi : ℂ) * phiComplex w) atTop wedge := by
  rw [isOpen_wedge.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro w₀ hw₀
  have hc := (phiComplex_diff.continuousOn.continuousAt (isOpen_strip.mem_nhds hw₀.1)).const_mul
    (Real.sqrt Real.pi : ℂ)
  have hlim := ((shifted_limit hw₀).add ((side_limit hw₀).const_mul I)).add (reflected_limit hw₀)
  simp only [mul_zero, add_zero] at hlim
  have hL : Tendsto (fun p : ℕ × ℂ => gaussPair p.1 p.2) (atTop ×ˢ 𝓝 w₀)
      (𝓝 ((Real.sqrt Real.pi : ℂ) * phiComplex w₀)) := by
    apply hlim.congr'
    filter_upwards [tendsto_snd.eventually (isOpen_wedge.mem_nhds hw₀)] with p hp
    have hh := gauss_contour (pow_pos (rate_pos p.1) 2) hp.1
    unfold gaussPair
    rw [hh, mul_add, mul_add, ← shifted_change_variables]
    unfold rayKernel
    ring
  exact ((hc.tendsto.comp tendsto_snd).prodMk_nhds hL).mono_right (nhds_le_uniformity _)

private lemma gaussPair_eq_H (n : ℕ) (w : ℂ) :
    gaussPair n w =
      (rate n : ℂ) * (2 * Complex.exp (-(rate n ^ 2 : ℝ) * w ^ 2) *
        H (-(rate n ^ 2)) (2 * (rate n ^ 2 : ℝ) * I * w)) := by
  let T := rate n ^ 2
  have hT : 0 < T := pow_pos (rate_pos n) 2
  have hpi : (0 : ℝ) < Real.pi / 8 := by positivity
  have hi (z : ℂ) : IntegrableOn
      (fun u : ℝ => gauss T z (u : ℂ) * phiComplex (u : ℂ)) (Ioi 0) := by
    simpa using gauss_phi_integrable hT z (b := 0) (by simpa using hpi)
  unfold gaussPair H
  change (rate n : ℂ) * _ = (rate n : ℂ) *
    (2 * Complex.exp (-(T : ℂ) * w ^ 2) *
      ∫ u in Ioi (0 : ℝ), (↑(Real.exp (-T * u ^ 2) * phi u) : ℂ) *
        Complex.cos (2 * (T : ℂ) * I * w * (u : ℂ)))
  congr 1
  rw [← integral_add (hi w) (hi (-w)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have ha : gauss T w (u : ℂ) =
      Complex.exp (-(T : ℂ) * w ^ 2) * Complex.exp (-(T : ℂ) * (u : ℂ) ^ 2) *
        Complex.exp (2 * (T : ℂ) * w * (u : ℂ)) := by
    rw [gauss, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hb : gauss T (-w) (u : ℂ) =
      Complex.exp (-(T : ℂ) * w ^ 2) * Complex.exp (-(T : ℂ) * (u : ℂ) ^ 2) *
        Complex.exp (-(2 * (T : ℂ) * w * (u : ℂ))) := by
    rw [gauss, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have harg : 2 * (T : ℂ) * I * w * (u : ℂ) * I = -(2 * (T : ℂ) * w * (u : ℂ)) := by
    calc
      _ = (2 * (T : ℂ) * w * (u : ℂ)) * (I * I) := by ring
      _ = _ := by rw [I_mul_I, mul_neg_one]
  have harg' : -(2 * (T : ℂ) * I * w * (u : ℂ)) * I = 2 * (T : ℂ) * w * (u : ℂ) := by
    rw [neg_mul, harg, neg_neg]
  rw [ha, hb, phi_eq, Complex.cos, harg, harg']
  push_cast
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333276.main) := by
  intro h
  obtain ⟨y₀, hy₀, hy⟩ := h
  obtain ⟨w, hw, hwz⟩ := phiComplex_zero
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  apply nonzero_of_uniform_limit isOpen_wedge convex_wedge.isPreconnected
    (phiComplex_diff.const_mul _ |>.mono (fun _ hw => hw.1))
    (by
      obtain ⟨v, hv, hn⟩ := phiComplex_nontrivial
      exact ⟨v, hv, mul_ne_zero hsqrt hn⟩)
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_wedge).mp gaussPair_limit)
    _ w hw (by simp [hwz])
  intro K hK hc
  by_cases he : K.Nonempty
  · obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn he Complex.continuous_re.continuousOn
    have hvp : 0 < v.re := wedge_real_pos (hK hv)
    have hR : Tendsto (fun n => 2 * (rate n * rate n) * v.re) atTop atTop := by
      exact ((rate_atTop.atTop_mul_atTop₀ rate_atTop).const_mul_atTop (by norm_num)).atTop_mul_const hvp
    filter_upwards [hR.eventually (Ici_mem_atTop y₀)] with n hn
    refine ⟨(gaussPair_diff n).differentiableOn, fun z hz => ?_⟩
    rw [gaussPair_eq_H]
    apply mul_ne_zero (by exact_mod_cast (rate_pos n).ne')
    apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    apply hy _ _ (neg_lt_zero.mpr (pow_pos (rate_pos n) 2))
    have hzz : (2 * (rate n ^ 2 : ℝ) * I * z : ℂ).im = 2 * rate n ^ 2 * z.re := by
      norm_num [Complex.mul_re, Complex.mul_im, pow_two]
    rw [hzz, abs_of_nonneg (by have := wedge_real_pos (hK hz); positivity)]
    exact (show y₀ ≤ 2 * rate n ^ 2 * v.re by simpa [pow_two] using hn).trans
      (mul_le_mul_of_nonneg_left (hmin hz) (by positivity))
  · exact .of_forall fun n => ⟨(gaussPair_diff n).differentiableOn, fun z hz => (he ⟨z, hz⟩).elim⟩
