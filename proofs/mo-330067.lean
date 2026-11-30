import OMAStatements.S_mo_330067

/-!
# Tight upper bound for partial sums of the Riemann zeta Dirichlet series

We prove that for every real `s > 0` with `s ≠ 1` and every real `x > 0`:
`∑_{1 ≤ n ≤ x} n^{-s} ≤ Re ζ(s) - 1/((s - 1) x^{s - 1}) + 1/(2 x^s)`.

The proof expresses `ζ(s) - 1/(s - 1)` on `Re(s) > 0` via the Euler-Maclaurin difference
series, identifies it with `riemannZeta s` by analytic continuation from `Re(s) > 1`, and
bounds both the infinite tail and the fractional remainder `[x, ⌊x⌋ + 1]` via the trapezoid
inequality from convexity of `t ↦ t^{-s}` on `(0, ∞)`.
-/

open Set MeasureTheory Filter Topology Real

namespace MO330067Proof

/-! ### Part 1: Analytic Continuation of the Euler-Maclaurin Series -/

/-- Euler-Maclaurin remainder term for `[n + 1, n + 2]` in the complex plane. -/
noncomputable def zetaTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) ^ (-s) -
    ((((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s))

/-- Integral representation of `zetaTerm n s` for `s ≠ 1`. -/
lemma zetaTerm_eq_integral {n : ℕ} {s : ℂ} (hs : s ≠ 1) (hs0 : s ≠ 0) :
    zetaTerm n s =
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        s * (((n + 2 : ℝ) - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1)) := by
  have ha_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hab : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hzero_not_mem : (0 : ℝ) ∉ uIcc (n + 1 : ℝ) (n + 2 : ℝ) := by
    rw [uIcc_of_le hab]
    exact fun h => by linarith [h.1]
  have hx_pos : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), 0 < x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    linarith [hx.1]
  have hint_m1 : (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x : ℂ) ^ (-s - 1)) =
      (((n + 2 : ℝ) : ℂ) ^ (-s) - ((n + 1 : ℝ) : ℂ) ^ (-s)) / (-s) := by
    have h := _root_.integral_cpow (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -s - 1)
      (Or.inr ⟨by intro heq; apply hs0; linear_combination -heq, hzero_not_mem⟩)
    simpa [sub_add_cancel] using h
  have hint_0 : (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x : ℂ) ^ (-s)) =
      (((n + 2 : ℝ) : ℂ) ^ (1 - s) - ((n + 1 : ℝ) : ℂ) ^ (1 - s)) / (1 - s) := by
    have h := _root_.integral_cpow (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (r := -s)
      (Or.inr ⟨by intro heq; apply hs; linear_combination -heq, hzero_not_mem⟩)
    simpa [sub_eq_add_neg, add_comm] using h
  have hcongr : (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        s * (((n + 2 : ℝ) - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1))) =
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ((s * ((n + 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1) - s * (x : ℂ) ^ (-s)) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx_pos x hx).ne'
    have hpow : (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
      conv_lhs => congr; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    have hc2 : (((n + 2 : ℝ) - x : ℝ) : ℂ) = ((n + 2 : ℝ) : ℂ) - (x : ℂ) := by push_cast; rfl
    rw [hc2]
    calc s * (((n + 2 : ℝ) : ℂ) - (x : ℂ)) * (x : ℂ) ^ (-s - 1)
        = (s * ((n + 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1) - s * ((x : ℂ) * (x : ℂ) ^ (-s - 1)) := by ring
      _ = (s * ((n + 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1) - s * (x : ℂ) ^ (-s) := by rw [hpow]
  have hi1 : IntervalIntegrable (fun x : ℝ => (s * ((n + 2 : ℝ) : ℂ)) * (x : ℂ) ^ (-s - 1))
      volume (n + 1 : ℝ) (n + 2 : ℝ) :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr hzero_not_mem)).const_mul _
  have hi2 : IntervalIntegrable (fun x : ℝ => s * (x : ℂ) ^ (-s))
      volume (n + 1 : ℝ) (n + 2 : ℝ) :=
    (intervalIntegral.intervalIntegrable_cpow (Or.inr hzero_not_mem)).const_mul _
  rw [hcongr, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint_m1, hint_0]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have h_n1_ne : (((n + 1 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have h_n2_ne : (((n + 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp1 : ((n + 1 : ℝ) : ℂ) ^ (1 - s) = ((n + 1 : ℝ) : ℂ) * ((n + 1 : ℝ) : ℂ) ^ (-s) := by
    conv_lhs => rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ h_n1_ne, Complex.cpow_one]
  have hp2 : ((n + 2 : ℝ) : ℂ) ^ (1 - s) = ((n + 2 : ℝ) : ℂ) * ((n + 2 : ℝ) : ℂ) ^ (-s) := by
    conv_lhs => rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ h_n2_ne, Complex.cpow_one]
  have hn1_c : ((n + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hn2_c : ((n + 2 : ℝ) : ℂ) = ((n + 2 : ℕ) : ℂ) := by push_cast; rfl
  unfold zetaTerm
  rw [← hn1_c, ← hn2_c, hp1, hp2]
  have hn21 : ((n + 2 : ℝ) : ℂ) = ((n + 1 : ℝ) : ℂ) + 1 := by push_cast; ring
  field_simp [hs0, h1s]
  rw [hn21]
  ring

/-- Norm bound `‖zetaTerm n s‖ ≤ ‖s‖ / (n + 1)^(s.re + 1)` for `s.re > 0`, `s ≠ 1`. -/
lemma norm_zetaTerm_le {n : ℕ} {s : ℂ} (hre : 0 < s.re) (hs : s ≠ 1) :
    ‖zetaTerm n s‖ ≤ ‖s‖ / ((n + 1 : ℝ) ^ (s.re + 1)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  rw [zetaTerm_eq_integral hs hs0]
  have hab : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hbd : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ),
      ‖s * (((n + 2 : ℝ) - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1))‖ ≤
        ‖s‖ / ((n + 1 : ℝ) ^ (s.re + 1)) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx.2])]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre_eq : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre_eq, Real.rpow_neg hx_pos.le, ← div_eq_mul_inv]
    have hmul_le : ‖s‖ * ((n + 2 : ℝ) - x) ≤ ‖s‖ * 1 := by
      gcongr; linarith [hx.1]
    have hden_le : ((n + 1 : ℝ) ^ (s.re + 1)) ≤ x ^ (s.re + 1) :=
      Real.rpow_le_rpow (by positivity) hx.1 (by positivity)
    calc (‖s‖ * ((n + 2 : ℝ) - x)) / x ^ (s.re + 1)
        ≤ (‖s‖ * 1) / x ^ (s.re + 1) := div_le_div_of_nonneg_right hmul_le (by positivity)
      _ ≤ ‖s‖ / ((n + 1 : ℝ) ^ (s.re + 1)) := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (norm_nonneg s) (by positivity) hden_le
  calc ‖∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
          s * (((n + 2 : ℝ) - x : ℝ) : ℂ) * ((x : ℂ) ^ (-s - 1))‖
      ≤ (‖s‖ / ((n + 1 : ℝ) ^ (s.re + 1))) * |(n + 2 : ℝ) - (n + 1 : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hbd x (Set.uIoc_subset_uIcc hx))
    _ = ‖s‖ / ((n + 1 : ℝ) ^ (s.re + 1)) := by
        rw [show (n + 2 : ℝ) - (n + 1 : ℝ) = 1 by ring, abs_one, mul_one]

/-- Summability of `zetaTerm n s` on `{s | 0 < s.re ∧ s ≠ 1}`. -/
lemma summable_zetaTerm {s : ℂ} (hre : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun n : ℕ => zetaTerm n s) := by
  have hsum_real : Summable (fun n : ℕ => ‖s‖ / ((n + 1 : ℝ) ^ (s.re + 1))) := by
    have hs1 : 1 < s.re + 1 := by linarith
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (s.re + 1))) :=
      Real.summable_one_div_nat_rpow.mpr hs1
    have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (s.re + 1))) :=
      (summable_nat_add_iff 1).mpr hbase
    simpa [div_eq_mul_inv, Nat.cast_add_one] using hshift.mul_left ‖s‖
  exact Summable.of_norm_bounded hsum_real (fun n => norm_zetaTerm_le hre hs)

/-- Domain `U = {s : ℂ | 0 < s.re ∧ s ≠ 1}`. -/
def domainU : Set ℂ := {s : ℂ | 0 < s.re ∧ s ≠ 1}

lemma isOpen_domainU : IsOpen domainU :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

lemma isPreconnected_domainU : IsPreconnected domainU := by
  let U1 : Set ℂ := {s : ℂ | 1 < s.re}
  let U2 : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let U3 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  let U4 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hcov : domainU = U1 ∪ U2 ∪ U3 ∪ U4 := by
    ext s
    simp only [domainU, U1, U2, U3, U4, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · have him_ne : s.im ≠ 0 := by
          intro him0
          apply hne
          exact Complex.ext heq him0
        rcases lt_or_gt_of_ne him_ne with hneg | hpos
        · exact Or.inl (Or.inr ⟨hre, hneg⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hre, hpos⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
    · intro h
      rcases h with ((h1 | h2) | h3) | h4
      · exact ⟨by linarith, fun h => by rw [h, Complex.one_re] at h1; linarith⟩
      · exact ⟨h2.1, fun h => by rw [h, Complex.one_im] at h2; exact lt_irrefl 0 h2.2⟩
      · exact ⟨h3.1, fun h => by rw [h, Complex.one_im] at h3; exact lt_irrefl 0 h3.2⟩
      · exact ⟨h4.1, fun h => by rw [h, Complex.one_re] at h4; linarith⟩
  rw [hcov]
  have hconv_gt : ∀ {u v c a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → c < u → c < v → c < a * u + b * v := by
    intro u v c a b ha hb hab hu hv
    rcases ha.eq_or_lt with rfl | ha_pos
    · have : b = 1 := by linarith
      simpa [this] using hv
    · calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ < a * u + b * v := by nlinarith [mul_pos ha_pos (sub_pos.mpr hu), mul_nonneg hb (sub_pos.mpr hv).le]
  have hconv_lt : ∀ {u v c a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → u < c → v < c → a * u + b * v < c := by
    intro u v c a b ha hb hab hu hv
    have := hconv_gt (u := -u) (v := -v) (c := -c) ha hb hab (by linarith) (by linarith)
    linarith
  have hc1 : Convex ℝ U1 := fun x hx y hy a b ha hb hab => by
    change 1 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    exact hconv_gt ha hb hab hx hy
  have hc2 : Convex ℝ U2 := fun x hx y hy a b ha hb hab => by
    change 0 < (a • x + b • y).re ∧ 0 < (a • x + b • y).im
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨hconv_gt ha hb hab hx.1 hy.1, hconv_gt ha hb hab hx.2 hy.2⟩
  have hc3 : Convex ℝ U3 := fun x hx y hy a b ha hb hab => by
    change 0 < (a • x + b • y).re ∧ (a • x + b • y).im < 0
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨hconv_gt ha hb hab hx.1 hy.1, hconv_lt ha hb hab hx.2 hy.2⟩
  have hc4 : Convex ℝ U4 := fun x hx y hy a b ha hb hab => by
    change 0 < (a • x + b • y).re ∧ (a • x + b • y).re < 1
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
    exact ⟨hconv_gt ha hb hab hx.1 hy.1, hconv_lt ha hb hab hx.2 hy.2⟩
  have h12 : IsPreconnected (U1 ∪ U2) :=
    hc1.isPreconnected.union (2 + Complex.I) (by simp [U1]) (by simp [U2]) hc2.isPreconnected
  have h123 : IsPreconnected ((U1 ∪ U2) ∪ U3) :=
    h12.union (2 - Complex.I) (Or.inl (by simp [U1])) (by simp [U3]) hc3.isPreconnected
  exact h123.union (1 / 2 + Complex.I) (Or.inl (Or.inr (by simp [U2])))
    (by simp [U4]; norm_num) hc4.isPreconnected

/-- Differentiability of `∑' n, zetaTerm n s` on `domainU` via locally uniform convergence. -/
lemma differentiableOn_tsum_zetaTerm :
    DifferentiableOn ℂ (fun s => ∑' n : ℕ, zetaTerm n s) domainU := by
  intro s₀ hs₀
  refine (DifferentiableAt.differentiableWithinAt ?_)
  set r : ℝ := min (s₀.re / 2) (‖s₀ - 1‖ / 2)
  have hs₀_ne1 : s₀ ≠ 1 := hs₀.2
  have hr_pos : 0 < r := lt_min (by linarith [hs₀.1]) (half_pos (norm_sub_pos_iff.mpr hs₀_ne1))
  set V : Set ℂ := Metric.ball s₀ r
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hV_sub : V ⊆ domainU := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hw_re_sub : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
      simpa using Complex.abs_re_le_norm (w - s₀)
    have hw_re : 0 < w.re := by
      have : w.re ≥ s₀.re - r := by linarith [abs_le.mp (hw_re_sub.trans hw.le)]
      linarith [min_le_left (s₀.re / 2) (‖s₀ - 1‖ / 2), hs₀.1]
    have hw_ne1 : w ≠ 1 := by
      intro h
      rw [h] at hw
      have : ‖s₀ - 1‖ ≤ r := by
        rw [norm_sub_rev]; exact hw.le
      linarith [min_le_right (s₀.re / 2) (‖s₀ - 1‖ / 2), norm_sub_pos_iff.mpr hs₀_ne1]
    exact ⟨hw_re, hw_ne1⟩
  have hu : Summable (fun n : ℕ => (‖s₀‖ + r) / ((n + 1 : ℝ) ^ (s₀.re / 2 + 1))) := by
    have hs1 : 1 < s₀.re / 2 + 1 := by linarith [hs₀.1]
    have hbase := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs1)
    simpa [div_eq_mul_inv, Nat.cast_add_one] using hbase.mul_left (‖s₀‖ + r)
  have hdiff_each : ∀ n : ℕ, DifferentiableOn ℂ (zetaTerm n) V := by
    intro n w hw
    have hw1 : 1 - w ≠ 0 := sub_ne_zero.mpr (hV_sub hw).2.symm
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos n).ne'
    have hn2 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_pos (n + 1)).ne'
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-z)) w :=
      (differentiableAt_id.neg).const_cpow (Or.inl hn1)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - z)) w :=
      (differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow (Or.inl hn2)
    have hd3 : DifferentiableAt ℂ (fun z : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - z)) w :=
      (differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow (Or.inl hn1)
    have hd_num : DifferentiableAt ℂ (fun z : ℂ =>
        ((n + 2 : ℕ) : ℂ) ^ (1 - z) - ((n + 1 : ℕ) : ℂ) ^ (1 - z)) w := hd2.sub hd3
    have hd_den : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w :=
      (differentiableAt_const 1).sub differentiableAt_id
    exact (hd1.sub (hd_num.div hd_den hw1)).differentiableWithinAt
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ V →
      ‖zetaTerm n w‖ ≤ (‖s₀‖ + r) / ((n + 1 : ℝ) ^ (s₀.re / 2 + 1)) := by
    intro n w hw
    have hwin := hV_sub hw
    have hbd := norm_zetaTerm_le (n := n) hwin.1 hwin.2
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hw_norm : ‖w‖ ≤ ‖s₀‖ + r := by
      calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ r + ‖s₀‖ := by linarith [hw]
        _ = ‖s₀‖ + r := add_comm _ _
    have hw_re_ge : s₀.re / 2 ≤ w.re := by
      have : |w.re - s₀.re| ≤ ‖w - s₀‖ := by simpa using Complex.abs_re_le_norm (w - s₀)
      linarith [abs_le.mp (this.trans hw.le), min_le_left (s₀.re / 2) (‖s₀ - 1‖ / 2)]
    have hn1_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hden_le : (n + 1 : ℝ) ^ (s₀.re / 2 + 1) ≤ (n + 1 : ℝ) ^ (w.re + 1) :=
      Real.rpow_le_rpow_of_exponent_le hn1_ge1 (by linarith)
    calc ‖zetaTerm n w‖ ≤ ‖w‖ / ((n + 1 : ℝ) ^ (w.re + 1)) := hbd
      _ ≤ (‖s₀‖ + r) / ((n + 1 : ℝ) ^ (w.re + 1)) :=
          div_le_div_of_nonneg_right hw_norm (by positivity)
      _ ≤ (‖s₀‖ + r) / ((n + 1 : ℝ) ^ (s₀.re / 2 + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hdiffV := Complex.differentiableOn_tsum_of_summable_norm hu hdiff_each hV_open hbound
  exact hdiffV.differentiableAt (hV_open.mem_nhds (Metric.mem_ball_self hr_pos))

/-- Telescoping finite-sum identity for `zetaTerm n s`. -/
lemma sum_zetaTerm_eq (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    1 / (s - 1) + ∑ n ∈ Finset.range N, zetaTerm n s =
      (∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) ^ s) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have h_neg : (1 : ℂ) / (s - 1) = - (1 / (1 - s)) := by field_simp [hs1, h1s]; ring
  have hdiv_neg : ∀ z : ℂ, z / (1 - s) = - (z / (s - 1)) := fun z => by
    field_simp [hs1, h1s]; ring
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
    unfold zetaTerm
    have hpow_neg : ((N + 1 : ℕ) : ℂ) ^ (-s) = 1 / ((N + 1 : ℕ) : ℂ) ^ s := by
      rw [Complex.cpow_neg, one_div]
    rw [hpow_neg, hdiv_neg]
    push_cast
    ring

/-- Representation of `riemannZeta s` by `zetaTerm` on `1 < s.re`. -/
lemma riemannZeta_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + ∑' n : ℕ, zetaTerm n s := by
  have hre : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs; exact lt_irrefl 1 hs
  have hsum_z := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsumm_z : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) := by
    have h1 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    simpa [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr h1
  have hsumm_t := summable_zetaTerm hre hs1
  have htend_lhs : Tendsto (fun N : ℕ => 1 / (s - 1) + ∑ n ∈ Finset.range N, zetaTerm n s)
      atTop (𝓝 (1 / (s - 1) + ∑' n : ℕ, zetaTerm n s)) :=
    tendsto_const_nhds.add hsumm_t.hasSum.tendsto_sum_nat
  have htend_rem : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1))
      atTop (𝓝 0) := by
    rw [← zero_div (s - 1)]
    refine Tendsto.div_const ?_ (s - 1)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq_norm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((N + 1 : ℝ) ^ (1 - s.re)) := by
      intro N
      have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
      have : (((N + 1 : ℕ) : ℂ)) = ((N + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.sub_re, Complex.one_re]
    simp_rw [heq_norm]
    have hneg : 1 - s.re < 0 := by linarith
    have ht_inv : Tendsto (fun N : ℕ => ((N + 1 : ℝ) ^ (s.re - 1))⁻¹) atTop (𝓝 0) := by
      refine Tendsto.inv_tendsto_atTop ?_
      exact (tendsto_rpow_atTop (by linarith : 0 < s.re - 1)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine ht_inv.congr (fun N => ?_)
    rw [← Real.rpow_neg (by positivity), neg_sub]
  have htend_rhs : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) ^ s) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1))
      atTop (𝓝 (riemannZeta s)) := by
    rw [hsum_z, ← add_zero (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s)]
    refine Tendsto.add ?_ htend_rem
    simpa [Nat.cast_add_one] using hsumm_z.hasSum.tendsto_sum_nat
  have hfn_eq : (fun N : ℕ => 1 / (s - 1) + ∑ n ∈ Finset.range N, zetaTerm n s) =
      (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) ^ s) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)) := funext (fun N => sum_zetaTerm_eq N hs1)
  rw [hfn_eq] at htend_lhs
  exact (tendsto_nhds_unique htend_rhs htend_lhs)

/-- Analytic continuation: `riemannZeta s = 1 / (s - 1) + ∑' n, zetaTerm n s` on `domainU`. -/
lemma riemannZeta_eq_tsum_zetaTerm {s : ℂ} (hre : 0 < s.re) (hs : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + ∑' n : ℕ, zetaTerm n s := by
  let f : ℂ → ℂ := riemannZeta
  let g : ℂ → ℂ := fun z => 1 / (z - 1) + ∑' n : ℕ, zetaTerm n z
  have hf_diff : DifferentiableOn ℂ f domainU := fun z hz =>
    (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g domainU := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => (1 : ℂ) / (z - 1)) domainU := fun z hz =>
      ((differentiableAt_const (1 : ℂ)).div (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
        (sub_ne_zero.mpr hz.2)).differentiableWithinAt
    exact h1.add differentiableOn_tsum_zetaTerm
  have hf_an : AnalyticOnNhd ℂ f domainU := hf_diff.analyticOnNhd isOpen_domainU
  have hg_an : AnalyticOnNhd ℂ g domainU := hg_diff.analyticOnNhd isOpen_domainU
  have hz₀ : (2 : ℂ) ∈ domainU := ⟨by norm_num, by norm_num⟩
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    exact riemannZeta_eq_of_one_lt_re hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_domainU hz₀ hev ⟨hre, hs⟩

/-! ### Part 2: Real Specialization and Tail Splitting -/

/-- Real Euler-Maclaurin remainder term for `[n + 1, n + 2]`. -/
noncomputable def zetaTermR (n : ℕ) (s : ℝ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) ^ (-s) -
    ((((n + 2 : ℕ) : ℝ) ^ (1 - s) - ((n + 1 : ℕ) : ℝ) ^ (1 - s)) / (1 - s))

lemma zetaTerm_ofReal (n : ℕ) (s : ℝ) :
    zetaTerm n (s : ℂ) = (zetaTermR n s : ℂ) := by
  unfold zetaTerm zetaTermR
  have hc1 : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  have hc2 : ((n + 2 : ℕ) : ℂ) = (((n + 2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  have hp1 : (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-(s : ℂ)) = ((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
  have hp2 : (((n + 2 : ℕ) : ℝ) : ℂ) ^ (1 - (s : ℂ)) = ((((n + 2 : ℕ) : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (by positivity)]
  have hp3 : (((n + 1 : ℕ) : ℝ) : ℂ) ^ (1 - (s : ℂ)) = ((((n + 1 : ℕ) : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (by positivity)]
  rw [hc1, hc2, hp1, hp2, hp3]
  push_cast
  rfl

lemma summable_zetaTermR {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Summable (fun n : ℕ => zetaTermR n s) := by
  have hre : 0 < (s : ℂ).re := by simpa using hs0
  have hs1c : (s : ℂ) ≠ 1 := by exact_mod_cast hs1
  have h := Complex.reCLM.summable (summable_zetaTerm hre hs1c)
  refine h.congr (fun n => ?_)
  change (zetaTerm n (s : ℂ)).re = zetaTermR n s
  rw [zetaTerm_ofReal, Complex.ofReal_re]

/-- Exact splitting of `(riemannZeta s).re` at any natural cutoff `N`. -/
lemma riemannZeta_re_split {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (N : ℕ) :
    (riemannZeta (s : ℂ)).re =
      (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) + ((N + 1 : ℝ) ^ (1 - s)) / (s - 1) +
        ∑' k : ℕ, zetaTermR (N + k) s := by
  have hre : 0 < (s : ℂ).re := by simpa using hs0
  have hs1c : (s : ℂ) ≠ 1 := by exact_mod_cast hs1
  have hzeta := riemannZeta_eq_tsum_zetaTerm hre hs1c
  have hre_eq : (riemannZeta (s : ℂ)).re = 1 / (s - 1) + ∑' n : ℕ, zetaTermR n s := by
    rw [hzeta, Complex.add_re]
    congr 1
    · norm_cast
    · have hsum_re : (∑' n : ℕ, zetaTerm n (s : ℂ)) = ((∑' n : ℕ, zetaTermR n s : ℝ) : ℂ) := by
        simp_rw [zetaTerm_ofReal]
        exact (Complex.ofRealCLM.map_tsum (summable_zetaTermR hs0 hs1)).symm
      rw [hsum_re, Complex.ofReal_re]
  have hsplit := (summable_zetaTermR hs0 hs1).sum_add_tsum_nat_add N
  rw [← hsplit] at hre_eq
  have hfin : 1 / (s - 1) + ∑ n ∈ Finset.range N, zetaTermR n s =
      (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) + ((N + 1 : ℝ) ^ (1 - s)) / (s - 1) := by
    have h_c := sum_zetaTerm_eq N hs1c
    have h_re := congrArg Complex.re h_c
    have h1 : (1 / ((s : ℂ) - 1) + ∑ n ∈ Finset.range N, zetaTerm n (s : ℂ)).re =
        1 / (s - 1) + ∑ n ∈ Finset.range N, zetaTermR n s := by
      rw [Complex.add_re, Complex.re_sum]
      simp_rw [zetaTerm_ofReal, Complex.ofReal_re]
      congr 1; norm_cast
    have h2 : ((∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℂ) ^ (s : ℂ)) +
          ((N + 1 : ℕ) : ℂ) ^ (1 - (s : ℂ)) / ((s : ℂ) - 1)).re =
        (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) + ((N + 1 : ℝ) ^ (1 - s)) / (s - 1) := by
      rw [Complex.add_re, Complex.re_sum]
      congr 1
      · have hIcc : ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s =
            ∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℝ) ^ s := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
          · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_Icc] at hm1 hm2; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm; congr 2; exact_mod_cast (by omega : m = m - 1 + 1)
        rw [hIcc]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have hc : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        have hp : (((n + 1 : ℕ) : ℝ) : ℂ) ^ (s : ℂ) = ((((n + 1 : ℕ) : ℝ) ^ s : ℝ) : ℂ) :=
          (Complex.ofReal_cpow (by positivity) s).symm
        rw [hc, hp]
        norm_cast
      · have hc : ((N + 1 : ℕ) : ℂ) = ((N + 1 : ℝ) : ℂ) := by push_cast; rfl
        have hp : ((N + 1 : ℝ) : ℂ) ^ (1 - (s : ℂ)) = (((N + 1 : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow (by positivity)]
        rw [hc, hp]
        norm_cast
    linarith
  have hcomm : (∑' k : ℕ, zetaTermR (k + N) s) = ∑' k : ℕ, zetaTermR (N + k) s := by
    congr 1; ext k; rw [add_comm]
  rw [hcomm] at hre_eq
  linarith

/-! ### Part 3: Convexity and the Trapezoid Inequality -/

lemma convexOn_rpow_neg {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ => t ^ (-s)) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt.differentiableWithinAt
  · have hderiv_eq : EqOn (deriv (fun t : ℝ => t ^ (-s))) (fun t : ℝ => -s * t ^ (-s - 1)) (Ioi 0) := by
      intro x hx
      exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv
    refine DifferentiableOn.congr ?_ hderiv_eq
    intro x hx
    exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (-s)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hderiv_eq : EqOn (deriv (fun t : ℝ => t ^ (-s))) (fun t : ℝ => -s * t ^ (-s - 1)) (Ioi 0) := by
      intro y hy
      exact (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv
    have hwithin : HasDerivWithinAt (deriv (fun t : ℝ => t ^ (-s)))
        (-s * ((-s - 1) * x ^ (-s - 1 - 1))) (Ioi 0) x := by
      have hd := (Real.hasDerivAt_rpow_const (p := -s - 1) (Or.inl hx.ne')).const_mul (-s)
      exact hd.hasDerivWithinAt.congr hderiv_eq (hderiv_eq hx)
    have hderiv2 : (deriv^[2] (fun t : ℝ => t ^ (-s))) x = -s * ((-s - 1) * x ^ (-s - 1 - 1)) := by
      change deriv (deriv (fun t : ℝ => t ^ (-s))) x = _
      rw [← hwithin.derivWithin (isOpen_Ioi.uniqueDiffWithinAt hx), derivWithin_of_isOpen isOpen_Ioi hx]
    rw [hderiv2]
    have hx_nonneg : 0 ≤ x ^ (-s - 1 - 1) := Real.rpow_nonneg hx.le _
    nlinarith [mul_nonneg (show 0 ≤ -s * (-s - 1) by nlinarith) hx_nonneg]

/-- Trapezoid upper bound for the integral of `t ^ (-s)` on `[a, b] ⊂ (0, ∞)`. -/
lemma integral_rpow_neg_le_trapezoid {s a b : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1)
    (ha : 0 < a) (hab : a ≤ b) :
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) ≤ ((b - a) / 2) * (a ^ (-s) + b ^ (-s)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have h0_not : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; exact fun h => by linarith [h.1]
  have hint_eq : ∫ t in a..b, t ^ (-s) = (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
    have h := _root_.integral_rpow (a := a) (b := b) (r := -s)
      (Or.inr ⟨fun heq => hs1 (by linarith), h0_not⟩)
    simpa [sub_eq_add_neg, add_comm] using h
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  have hconv := convexOn_rpow_neg hs0
  have hpt : ∀ t ∈ Icc a b,
      t ^ (-s) ≤ ((b - t) / (b - a)) * a ^ (-s) + ((t - a) / (b - a)) * b ^ (-s) := by
    intro t ht
    have h1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba_pos.le
    have h2 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
      field_simp [hba_pos.ne']; ring
    have hcomb : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by
      simp only [smul_eq_mul]; field_simp [hba_pos.ne']; ring
    have hineq := hconv.2 (ha) (ha.trans hlt) h1 h2 hsum
    rw [hcomb] at hineq
    simpa [smul_eq_mul] using hineq
  have hi_lhs : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0_not)
  have hi_rhs : IntervalIntegrable (fun t : ℝ =>
      ((b - t) / (b - a)) * a ^ (-s) + ((t - a) / (b - a)) * b ^ (-s)) volume a b :=
    ((continuous_const.sub continuous_id |>.div_const _ |>.mul continuous_const).add
      (continuous_id.sub continuous_const |>.div_const _ |>.mul continuous_const)).intervalIntegrable
      (μ := volume) a b
  have hmono := intervalIntegral.integral_mono_on hab hi_lhs hi_rhs hpt
  have hrhs_eval : ∫ t in a..b, (((b - t) / (b - a)) * a ^ (-s) + ((t - a) / (b - a)) * b ^ (-s)) =
      ((b - a) / 2) * (a ^ (-s) + b ^ (-s)) := by
    let m : ℝ := (b ^ (-s) - a ^ (-s)) / (b - a)
    let c : ℝ := (b * a ^ (-s) - a * b ^ (-s)) / (b - a)
    have hlin : ∀ t : ℝ,
        ((b - t) / (b - a)) * a ^ (-s) + ((t - a) / (b - a)) * b ^ (-s) = m * t + c := by
      intro t; dsimp [m, c]; field_simp [hba_pos.ne']; ring
    simp_rw [hlin]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ => m * t).intervalIntegrable a b)
      ((by fun_prop : Continuous fun _ : ℝ => c).intervalIntegrable a b)]
    rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [m, c]
    field_simp [hba_pos.ne']; ring
  linarith [hint_eq, hmono, hrhs_eval]

/-! ### Part 4: Tail Bound and Main Inequality -/

/-- Each `zetaTermR n s` is at least `(1/2) * ((n+1)^(-s) - (n+2)^(-s))`. -/
lemma zetaTermR_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (n : ℕ) :
    (1 / 2 : ℝ) * (((n + 1 : ℝ) ^ (-s)) - ((n + 2 : ℝ) ^ (-s))) ≤ zetaTermR n s := by
  have htrap := integral_rpow_neg_le_trapezoid hs0 hs1
    (a := (n + 1 : ℝ)) (b := (n + 2 : ℝ)) (by positivity) (by linarith)
  have hdiff : ((n + 2 : ℝ) - (n + 1 : ℝ)) / 2 = 1 / 2 := by ring
  rw [hdiff] at htrap
  unfold zetaTermR
  push_cast
  linarith

/-- Tail lower bound `(1/2) * (N + 1)^(-s) ≤ ∑' k, zetaTermR (N + k) s`. -/
lemma tsum_zetaTermR_tail_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) (N : ℕ) :
    (1 / 2 : ℝ) * (N + 1 : ℝ) ^ (-s) ≤ ∑' k : ℕ, zetaTermR (N + k) s := by
  have hpart : ∀ K : ℕ,
      (1 / 2 : ℝ) * ((N + 1 : ℝ) ^ (-s) - (N + K + 1 : ℝ) ^ (-s)) ≤
        ∑ k ∈ Finset.range K, zetaTermR (N + k) s := by
    intro K
    have htele : (N + 1 : ℝ) ^ (-s) - (N + K + 1 : ℝ) ^ (-s) =
        ∑ k ∈ Finset.range K, (((N + k + 1 : ℕ) : ℝ) ^ (-s) - ((N + k + 2 : ℕ) : ℝ) ^ (-s)) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih]
        push_cast
        ring
    rw [htele, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    simpa [Nat.cast_add, add_assoc] using zetaTermR_ge hs0 hs1 (N + k)
  have hsumm_shift : Summable (fun k : ℕ => zetaTermR (N + k) s) := by
    have h_eq : (fun k : ℕ => zetaTermR (N + k) s) = (fun k : ℕ => zetaTermR (k + N) s) :=
      funext (fun k => by rw [add_comm])
    rw [h_eq]
    exact (summable_nat_add_iff N).mpr (summable_zetaTermR hs0 hs1)
  have htend_rhs : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, zetaTermR (N + k) s)
      atTop (𝓝 (∑' k : ℕ, zetaTermR (N + k) s)) :=
    hsumm_shift.hasSum.tendsto_sum_nat
  have htend_lhs : Tendsto (fun K : ℕ => (1 / 2 : ℝ) * ((N + 1 : ℝ) ^ (-s) - (N + K + 1 : ℝ) ^ (-s)))
      atTop (𝓝 ((1 / 2 : ℝ) * (N + 1 : ℝ) ^ (-s))) := by
    have ht_zero : Tendsto (fun K : ℕ => (N + K + 1 : ℝ) ^ (-s)) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun K : ℕ => ((N + K + 1 : ℝ) ^ s)⁻¹) atTop (𝓝 0) := by
        refine Tendsto.inv_tendsto_atTop ?_
        refine (tendsto_rpow_atTop hs0).comp ?_
        have hfun : (fun K : ℕ => (N : ℝ) + (K : ℝ) + 1) = (fun K : ℕ => (K : ℝ) + ((N : ℝ) + 1)) := by
          ext K; ring
        rw [hfun]
        exact tendsto_atTop_add_const_right _ ((N : ℝ) + 1) tendsto_natCast_atTop_atTop
      refine h_inv.congr (fun K => ?_)
      rw [Real.rpow_neg (by positivity)]
    have h := (tendsto_const_nhds (x := (N + 1 : ℝ) ^ (-s))).sub ht_zero |>.const_mul (1 / 2 : ℝ)
    simpa using h
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hpart)

end MO330067Proof

/-- Solution to mo-330067: tight partial-sum upper bound for all real `s > 0` (`s ≠ 1`) and `x > 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_330067.main := by
  intro s x hs0 hs1 hx
  set N : ℕ := Nat.floor x
  have hN_gt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_diff : (N : ℝ) + 1 - x ≤ 1 := by
    have hle : (N : ℝ) ≤ x := Nat.floor_le hx.le
    linarith
  have hsplit := MO330067Proof.riemannZeta_re_split hs0 hs1 N
  have htail := MO330067Proof.tsum_zetaTermR_tail_ge hs0 hs1 N
  have htrap := MO330067Proof.integral_rpow_neg_le_trapezoid hs0 hs1 hx hN_gt.le
  have htrap' : (((N + 1 : ℝ) ^ (1 - s)) - x ^ (1 - s)) / (1 - s) ≤
      (1 / 2 : ℝ) * (x ^ (-s) + (N + 1 : ℝ) ^ (-s)) := by
    have hbd : (((N + 1 : ℝ) - x) / 2) * (x ^ (-s) + (N + 1 : ℝ) ^ (-s)) ≤
        (1 / 2 : ℝ) * (x ^ (-s) + (N + 1 : ℝ) ^ (-s)) := by
      gcongr
    exact htrap.trans hbd
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h_eq : (((N + 1 : ℝ) ^ (1 - s)) - x ^ (1 - s)) / (1 - s) =
      x ^ (1 - s) / (s - 1) - ((N + 1 : ℝ) ^ (1 - s)) / (s - 1) := by
    field_simp [h1s_ne, hs1_ne]; ring
  have hxp1 : x ^ (1 - s) = 1 / x ^ (s - 1) := by
    rw [show 1 - s = -(s - 1) by ring, Real.rpow_neg hx.le, one_div]
  have hxp2 : x ^ (-s) = 1 / x ^ s := by
    rw [Real.rpow_neg hx.le, one_div]
  have h_main : (∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ s) ≤
      (riemannZeta (s : ℂ)).re - x ^ (1 - s) / (s - 1) + (1 / 2 : ℝ) * x ^ (-s) := by
    linarith [hsplit, htail, htrap', h_eq]
  rw [hxp1, hxp2] at h_main
  have h_alg1 : (1 / x ^ (s - 1)) / (s - 1) = 1 / ((s - 1) * x ^ (s - 1)) := by
    rw [div_div, mul_comm]
  have h_alg2 : (1 / 2 : ℝ) * (1 / x ^ s) = 1 / (2 * x ^ s) := by ring
  rw [h_alg1, h_alg2] at h_main
  exact h_main
