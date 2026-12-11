import OMAStatements.S_mo_217765

open OMA.S_mo_217765
open MeasureTheory

namespace EllipticNomeProof

private theorem rad_re (m : ℂ) (x : ℝ) :
    (rad m x).re = 1 - m.re * Real.sin x ^ 2 := by
  simp only [rad, Complex.sub_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem rad_im (m : ℂ) (x : ℝ) :
    (rad m x).im = -(m.im * Real.sin x ^ 2) := by
  simp only [rad, Complex.sub_im, Complex.one_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, zero_sub]

private theorem rad_re_pos {m : ℂ} (hm : m.re < 1) (x : ℝ) :
    0 < (rad m x).re := by
  rw [rad_re]
  by_cases h : 0 ≤ m.re
  · have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (x := x)) h
    linarith
  · have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg (Real.sin x))
    linarith

private theorem amp_pos {a : ℂ} (h : 0 < ‖a‖ + a.re) : 0 < amp a := by
  exact Real.sqrt_pos.2 (by linarith [h])

private theorem rad_good {m : ℂ} (hm : m.re < 1 ∨ m.im ≠ 0) (x : ℝ) :
    0 < ‖rad m x‖ + (rad m x).re := by
  have ha := Complex.abs_re_le_norm (rad m x)
  rcases hm with hm | hm
  · linarith [rad_re_pos hm x, norm_nonneg (rad m x)]
  · by_cases ht : Real.sin x ^ 2 = 0
    · rw [rad_re, ht, mul_zero, sub_zero]
      linarith [norm_nonneg (rad m x)]
    · have hne : (rad m x).im ≠ 0 := by
        rw [rad_im]
        exact neg_ne_zero.mpr (mul_ne_zero hm ht)
      have hs := Complex.sq_norm (rad m x)
      rw [Complex.normSq_apply] at hs
      have hh := neg_abs_le (rad m x).re
      by_contra! h
      have he : ‖rad m x‖ = -(rad m x).re := by linarith
      rw [he] at hs
      have hsq := sq_pos_of_ne_zero hne
      nlinarith

private theorem rad_cont (m : ℂ) : Continuous (rad m) := by
  unfold rad
  exact continuous_const.sub (continuous_const.mul
    (Complex.continuous_ofReal.comp (Real.continuous_sin.pow 2)))

private theorem leg_cont {m : ℂ} (hm : m.re < 1 ∨ m.im ≠ 0) :
    Continuous (fun x => R (rad m x)) ∧ Continuous (fun x => J (rad m x)) := by
  have hrad := rad_cont m
  have ha : Continuous (fun x => amp (rad m x)) :=
    Real.continuous_sqrt.comp ((hrad.norm.add (Complex.continuous_re.comp hrad)).div_const _)
  have hn (x : ℝ) : 0 < ‖rad m x‖ := by
    have hg := rad_good hm x
    linarith [Complex.re_le_norm (rad m x)]
  constructor
  · exact ha.div hrad.norm (fun x => (hn x).ne')
  · exact (Complex.continuous_im.comp hrad).neg.div
      ((continuous_const.mul ha).mul hrad.norm)
      (fun x => (mul_pos (mul_pos (by norm_num) (amp_pos (rad_good hm x))) (hn x)).ne')

private theorem leg_pos {m : ℂ} (hm : m.re < 1 ∨ m.im ≠ 0) : 0 < (leg m).re := by
  change 0 < ∫ x in (0 : ℝ)..Real.pi / 2, R (rad m x)
  have hR (x : ℝ) : 0 < R (rad m x) := by
    have hg := rad_good hm x
    have hn : 0 < ‖rad m x‖ := by linarith [Complex.re_le_norm (rad m x)]
    exact div_pos (amp_pos hg) hn
  have hp : (0 : ℝ) < Real.pi / 2 := by positivity
  exact intervalIntegral.integral_pos hp (leg_cont hm).1.continuousOn
    (fun x _ => (hR x).le) ⟨0, ⟨le_rfl, hp.le⟩, hR 0⟩

private theorem leg_im_zero {m : ℂ} (hm : m.im = 0) : (leg m).im = 0 := by
  change (∫ x in (0 : ℝ)..Real.pi / 2, J (rad m x)) = 0
  simp [J, rad_im, hm]

private theorem coord_id {a : ℂ} (h : 0 < ‖a‖ + a.re) :
    |J a| * (‖a‖ + a.re) = |a.im| * R a ∧
    |J a| * |a.im| = (‖a‖ - a.re) * R a := by
  have hn : 0 < ‖a‖ := by linarith [Complex.re_le_norm a]
  have ha := amp_pos h
  have hsq : amp a ^ 2 = (‖a‖ + a.re) / 2 := by
    exact Real.sq_sqrt (by linarith)
  have hs := Complex.sq_norm a
  rw [Complex.normSq_apply] at hs
  have hi := sq_abs a.im
  simp only [J, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hn), R]
  constructor <;> field_simp [ha.ne', hn.ne'] <;> nlinarith [congrArg (fun y : ℝ => y * |a.im|) hsq,
    congrArg (fun y : ℝ => y * (‖a‖ - a.re)) hsq]

private theorem leg_bound {m : ℂ} (hm : m.re < 1 ∨ m.im ≠ 0) {c d : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, c * |J (rad m x)| ≤ d * R (rad m x)) :
    c * |(leg m).im| ≤ d * (leg m).re := by
  change c * |∫ x in (0 : ℝ)..Real.pi / 2, J (rad m x)| ≤
    d * ∫ x in (0 : ℝ)..Real.pi / 2, R (rad m x)
  have hp : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  calc
    _ ≤ c * ∫ x in (0 : ℝ)..Real.pi / 2, |J (rad m x)| :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hp) hc
    _ ≤ _ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hp
        ((continuous_const.mul (leg_cont hm).2.abs).intervalIntegrable _ _)
        ((continuous_const.mul (leg_cont hm).1).intervalIntegrable _ _)
        (fun x _ => h x)

private theorem R_nonneg (a : ℂ) : 0 ≤ R a :=
  div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem abs_rad_im (m : ℂ) (x : ℝ) :
    |(rad m x).im| = |m.im| * Real.sin x ^ 2 := by
  rw [rad_im, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin x))]

private theorem first_bound {m : ℂ} (hm : m.re < 1) (x : ℝ) :
    (2 * (1 - m.re)) * |J (rad m x)| ≤ |m.im| * R (rad m x) := by
  let t := Real.sin x ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have ht₁ : t ≤ 1 := Real.sin_sq_le_one x
  rcases ht.eq_or_lt with hz | hp
  · have him : (rad m x).im = 0 := by rw [rad_im, show Real.sin x ^ 2 = 0 from hz.symm, mul_zero, neg_zero]
    simpa [J, him] using mul_nonneg (abs_nonneg m.im) (R_nonneg (rad m x))
  · have hr : 2 * (1 - m.re) * t ≤ ‖rad m x‖ + (rad m x).re := by
      have hre := Complex.re_le_norm (rad m x)
      rw [rad_re] at hre ⊢
      change 2 * (1 - m.re) * t ≤ ‖rad m x‖ + (1 - m.re * t)
      change 1 - m.re * t ≤ ‖rad m x‖ at hre
      linarith
    have hi := (coord_id (rad_good (Or.inl hm) x)).1
    rw [abs_rad_im] at hi
    refine le_of_mul_le_mul_right ?_ hp
    calc
      _ = |J (rad m x)| * (2 * (1 - m.re) * t) := by ring
      _ ≤ |J (rad m x)| * (‖rad m x‖ + (rad m x).re) :=
        mul_le_mul_of_nonneg_left hr (abs_nonneg _)
      _ = _ := by rw [hi]; change |m.im| * t * R (rad m x) = _; ring

private theorem complementary_norm {m : ℂ} (hm : ‖m‖ = 1) (x : ℝ) :
    ‖rad (1 - m) x‖ ≤ 1 := by
  let t := Real.sin x ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have ht₁ : t ≤ 1 := Real.sin_sq_le_one x
  have he : rad (1 - m) x = ((1 - t : ℝ) : ℂ) + m * (t : ℂ) := by
    unfold rad
    change 1 - (1 - m) * (t : ℂ) = _
    push_cast
    ring
  calc
    ‖rad (1 - m) x‖ ≤ ‖((1 - t : ℝ) : ℂ)‖ + ‖m * (t : ℂ)‖ := by
      rw [he]
      exact norm_add_le _ _
    _ = 1 := by
      rw [norm_mul, hm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht₁)]
      ring

private theorem second_bound {m : ℂ} (hm : ‖m‖ = 1) (hb : m.im ≠ 0) (x : ℝ) :
    |m.im| * |J (rad (1 - m) x)| ≤ (1 - m.re) * R (rad (1 - m) x) := by
  let t := Real.sin x ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hc : (1 - m).im ≠ 0 := by simpa using hb
  rcases ht.eq_or_lt with hz | hp
  · have him : (rad (1 - m) x).im = 0 := by rw [rad_im, show Real.sin x ^ 2 = 0 from hz.symm, mul_zero, neg_zero]
    have hD : 0 ≤ 1 - m.re := by linarith [Complex.re_le_norm m]
    simpa [J, him] using mul_nonneg hD (R_nonneg (rad (1 - m) x))
  · have hr : ‖rad (1 - m) x‖ - (rad (1 - m) x).re ≤ (1 - m.re) * t := by
      rw [rad_re]
      simp only [Complex.sub_re, Complex.one_re]
      change ‖rad (1 - m) x‖ - (1 - (1 - m.re) * t) ≤ _
      linarith [complementary_norm hm x]
    have hi := (coord_id (rad_good (Or.inr hc) x)).2
    rw [abs_rad_im] at hi
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hi
    refine le_of_mul_le_mul_right ?_ hp
    calc
      _ = |J (rad (1 - m) x)| * (|m.im| * t) := by ring
      _ = (‖rad (1 - m) x‖ - (rad (1 - m) x).re) * R (rad (1 - m) x) := hi
      _ ≤ ((1 - m.re) * t) * R (rad (1 - m) x) :=
        mul_le_mul_of_nonneg_right hr (R_nonneg _)
      _ = _ := by ring

private theorem quotient_pos {u v : ℂ} (hv : 0 < v.re)
    (h : 0 < u.re * v.re + u.im * v.im) : 0 < (u / v).re := by
  have hn : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hs : 0 < Complex.normSq v := Complex.normSq_pos.mpr hn
  rw [Complex.div_re, ← add_div]
  exact div_pos h hs

private theorem nonreal_case {m : ℂ} (hm : ‖m‖ = 1) (hA : m.re < 1) (hb : m.im ≠ 0) :
    0 < (K (1 - m) / K m).re := by
  have hc : (1 - m).im ≠ 0 := by simpa using hb
  have hk (z : ℂ) (hz : z.im ≠ 0) : K z = leg z :=
    if_neg (fun h => hz h.1)
  rw [hk _ hc, hk _ hb]
  have h₁ := leg_pos (Or.inl hA)
  have h₂ := leg_pos (Or.inr hc)
  have hD : 0 < 1 - m.re := sub_pos.mpr hA
  have hB : 0 < |m.im| := abs_pos.mpr hb
  have e₁ := leg_bound (Or.inl hA) (show 0 ≤ 2 * (1 - m.re) by positivity)
    (first_bound hA)
  have e₂ := leg_bound (Or.inr hc) hB.le (second_bound hm hb)
  have ep := mul_le_mul e₁ e₂ (mul_nonneg hB.le (abs_nonneg _))
    (mul_nonneg hB.le h₁.le)
  have ep' : ((1 - m.re) * |m.im|) * (2 * (|(leg (1 - m)).im| * |(leg m).im|)) ≤
      ((1 - m.re) * |m.im|) * ((leg (1 - m)).re * (leg m).re) := by
    calc
      _ = (2 * (1 - m.re) * |(leg m).im|) * (|m.im| * |(leg (1 - m)).im|) := by ring
      _ ≤ _ := ep
      _ = _ := by ring
  have e := le_of_mul_le_mul_left ep' (mul_pos hD hB)
  have ee := neg_abs_le ((leg (1 - m)).im * (leg m).im)
  rw [abs_mul] at ee
  apply quotient_pos h₁
  linarith [mul_pos h₂ h₁]

private theorem real_case : 0 < (K (1 - (-1 : ℂ)) / K (-1)).re := by
  have hk₁ : K (-1 : ℂ) = leg (-1) := by
    unfold K
    norm_num
  have hk₂ : K (1 - (-1 : ℂ)) =
      (leg (1 / (2 : ℂ)) - Complex.I * leg (1 - 1 / (2 : ℂ))) /
        (Real.sqrt 2 : ℂ) := by
    rw [show (1 - (-1 : ℂ)) = 2 by norm_num]
    unfold K
    norm_num
  have ht : (1 / (2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have h₁ : 0 < (leg (-1 : ℂ)).re := leg_pos (Or.inl (by norm_num))
  have h₂ : 0 < (leg (1 / (2 : ℂ))).re := leg_pos (Or.inl (by rw [ht]; norm_num))
  have hi : (leg (1 - 1 / (2 : ℂ))).im = 0 := leg_im_zero (by rw [ht]; simp)
  have hz : (leg (-1 : ℂ)).im = 0 := leg_im_zero (by simp)
  rw [hk₁]
  apply quotient_pos h₁
  have hp : 0 < (K (1 - (-1 : ℂ))).re := by
    rw [hk₂, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, hi, neg_zero, sub_zero]
    exact div_pos h₂ (Real.sqrt_pos.mpr (by norm_num))
  rw [hz, mul_zero, add_zero]
  exact mul_pos hp h₁

end EllipticNomeProof

open EllipticNomeProof in
theorem OMA.solution : type_of% @OMA.S_mo_217765.main := by
  intro k hk hk₁ hk₂
  let m := k ^ 2
  have hm : ‖m‖ = 1 := by simp [m, norm_pow, hk]
  have hne : m ≠ 1 := sq_ne_one_iff.mpr ⟨hk₁, hk₂⟩
  have hs := Complex.sq_norm m
  rw [Complex.normSq_apply, hm] at hs
  have hA : m.re < 1 := by
    have hr := Complex.re_le_norm m
    rw [hm] at hr
    refine lt_of_le_of_ne hr ?_
    intro h
    apply hne
    have hi : m.im = 0 := by
      rw [h] at hs
      by_contra hn
      nlinarith [sq_pos_of_ne_zero hn]
    exact Complex.ext (by simpa using h) (by simpa using hi)
  have hp : 0 < (K (1 - m) / K m).re := by
    by_cases hi : m.im = 0
    · have hsq : m.re ^ 2 = 1 := by rw [hi] at hs; nlinarith
      have hre := (sq_eq_one_iff.mp hsq).resolve_left hA.ne
      have he : m = -1 := Complex.ext (by simpa using hre) (by simpa using hi)
      rw [he]
      exact real_case
    · exact nonreal_case hm hA hi
  unfold nome
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  change ((-(Real.pi : ℂ)) * (K (1 - m) / K m)).re < 0
  simpa [Complex.mul_re, Complex.neg_re, Complex.neg_im] using
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hp)
