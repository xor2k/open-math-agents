import OMAStatements.S_mo_314558
import Mathlib.Analysis.Calculus.DerivativeTest

open Real Set MeasureTheory Filter
open OMA.S_mo_314558

private theorem lateral_projection (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (v θ : Ω → ℝ) (m r d : ℝ) (hr : 0 < r) (hr' : r ≤ π / 4) (hm : |m| ≤ r)
    (hθr : ∀ᵐ t ∂μ, |θ t - m| ≤ r) (hv : Integrable v μ) (hθ : Measurable θ)
    (hx : (∫ t, v t * cos (θ t) ∂μ) = 0) (hy : (∫ t, v t * sin (θ t) ∂μ) = d) :
    d * (cos r / sin r) ≤ ∫ t, |v t| ∂μ := by
  have hrπ : r < π := by linarith [pi_pos]
  have hrHalf : r < π / 2 := by linarith [pi_pos]
  have hsin : 0 < sin r := sin_pos_of_pos_of_lt_pi hr hrπ
  have hcos : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hrHalf⟩
  have hcosM : cos r ≤ cos m := by
    rw [← Real.cos_abs m]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hrπ.le hm
  have hvSin : Integrable (fun t => v t * sin (θ t)) μ :=
    hv.mul_bdd hθ.sin.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using abs_sin_le_one (θ t))
  have hvCos : Integrable (fun t => v t * cos (θ t)) μ :=
    hv.mul_bdd hθ.cos.aestronglyMeasurable
      (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using abs_cos_le_one (θ t))
  -- Project perpendicular to the midpoint heading.
  let p (t : Ω) : ℝ := v t * sin (θ t - m)
  have hpEq (t : Ω) :
      p t = (v t * sin (θ t)) * cos m - (v t * cos (θ t)) * sin m := by
    dsimp [p]
    rw [sin_sub]
    ring
  have hp : Integrable p μ :=
    ((hvSin.mul_const (cos m)).sub (hvCos.mul_const (sin m))).congr
      (ae_of_all _ fun t => (hpEq t).symm)
  have hproj : (∫ t, p t ∂μ) = d * cos m := by
    simp only [hpEq]
    rw [integral_sub (hvSin.mul_const _) (hvCos.mul_const _),
      integral_mul_const, integral_mul_const, hy, hx, zero_mul, sub_zero]
  have hpoint : ∀ᵐ t ∂μ, |p t| ≤ |v t| * sin r := by
    filter_upwards [hθr] with t ht
    dsimp [p]
    rw [abs_mul, abs_sin_eq_sin_abs_of_abs_le_pi (ht.trans hrπ.le)]
    exact mul_le_mul_of_nonneg_left
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg (θ t - m), pi_pos])
        hrHalf.le ht) (abs_nonneg _)
  have hupper := integral_mono_ae hp.abs (hv.abs.mul_const (sin r)) hpoint
  rw [integral_mul_const] at hupper
  have habs : |d * cos m| ≤ (∫ t, |v t| ∂μ) * sin r := by
    have h := norm_integral_le_integral_norm (μ := μ) p
    simp only [Real.norm_eq_abs, hproj] at h
    exact h.trans hupper
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hsin).2
  calc
    d * cos r ≤ |d| * cos r := mul_le_mul_of_nonneg_right (le_abs_self d) hcos.le
    _ ≤ |d| * cos m := mul_le_mul_of_nonneg_left hcosM (abs_nonneg d)
    _ = |d * cos m| := by rw [abs_mul, abs_of_nonneg (hcos.le.trans hcosM)]
    _ ≤ (∫ t, |v t| ∂μ) * sin r := habs

private theorem sidewaysCost_hasDerivAt {b d x : ℝ} (hb : b ≠ 0) (hx : sin x ≠ 0) :
    HasDerivAt (sidewaysCost b d) (4 * b * (sin x ^ 2 - d / (4 * b)) / sin x ^ 2) x := by
  have hquot := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx
  have hlin := (hasDerivAt_id x).const_mul (4 * b)
  have hnum : -sin x * sin x - cos x * cos x = -1 := by
    nlinarith only [sin_sq_add_cos_sq x]
  apply (hlin.add (hquot.const_mul d)).congr_deriv
  simp only [mul_one, hnum]
  field_simp [hb, hx]
  ring

private theorem cost_minimum (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    0 < bestHalfAngle b d ∧ bestHalfAngle b d ≤ π / 4 ∧
      ∀ α : ℝ, 0 < α → α ≤ π / 4 →
        sidewaysCost b d (bestHalfAngle b d) ≤ sidewaysCost b d α := by
  let a := bestHalfAngle b d
  let q := d / (4 * b)
  let z := √(min (1 / 2) q)
  have hscale : 0 < 4 * b := by positivity
  have hcut : 0 < min (1 / 2) q := lt_min (by norm_num) (div_pos hd hscale)
  have hπ : 0 < π / 4 := by positivity
  have hquarter : π / 4 ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsin {x : ℝ} (hx : 0 < x) (hx' : x ≤ π / 4) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hsin_sq_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π / 4) :
      sin x ^ 2 ≤ sin y ^ 2 :=
    pow_le_pow_left₀ (hsin hx (hxy.trans hy)).le
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hy.trans hquarter.2) hxy) 2
  have hsin_sq_quarter : sin (π / 4) ^ 2 = 1 / 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two, zero_div,
      sub_zero]
  have hz : z ≤ sin (π / 4) := by
    apply (sqrt_le_left (hsin hπ le_rfl).le).2
    rw [hsin_sq_quarter]
    exact min_le_left _ _
  have hzRange : z ∈ Icc (-1 : ℝ) 1 :=
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (sqrt_nonneg _), hz.trans (sin_le_one _)⟩
  have ha : 0 < a := arcsin_pos.2 (sqrt_pos.2 hcut)
  have ha' : a ≤ π / 4 := (arcsin_le_iff_le_sin hzRange hquarter).2 hz
  have hsa : sin a ^ 2 = min (1 / 2) q := by
    change sin (arcsin z) ^ 2 = _
    rw [sin_arcsin' hzRange, Real.sq_sqrt hcut.le]
  have hD (x : ℝ) (hx : 0 < x) (hx' : x ≤ π / 4) :
      HasDerivAt (sidewaysCost b d) (4 * b * (sin x ^ 2 - q) / sin x ^ 2) x :=
    sidewaysCost_hasDerivAt hb.ne' (hsin hx hx').ne'
  have hdiff : DifferentiableOn ℝ (sidewaysCost b d) (Ioc 0 (π / 4)) :=
    fun x hx => (hD x hx.1 hx.2).differentiableAt.differentiableWithinAt
  have hmin : IsMinOn (sidewaysCost b d) (Ioc 0 (π / 4)) a := by
    refine isMinOn_Ioc_of_deriv (hD a ha ha').continuousAt (hD _ hπ le_rfl).continuousAt
      (hdiff.mono fun _ hx => ⟨hx.1, hx.2.le.trans ha'⟩)
      (hdiff.mono fun _ hx => ⟨ha.trans hx.1, hx.2.le⟩) ?_ ?_
    · intro x hx
      rw [(hD x hx.1 (hx.2.le.trans ha')).deriv]
      have hsq : sin x ^ 2 ≤ q := calc
        sin x ^ 2 ≤ sin a ^ 2 := hsin_sq_mono hx.1 hx.2.le ha'
        _ = min (1 / 2) q := hsa
        _ ≤ q := min_le_right _ _
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hscale.le (sub_nonpos.mpr hsq)) (sq_nonneg _)
    · intro x hx
      rw [(hD x (ha.trans hx.1) hx.2.le).deriv]
      -- When a is strictly below π / 4, the minimum in bestHalfAngle is d / (4 * b).
      have hq : q ≤ 1 / 2 := by
        by_contra! h
        have heq : a = π / 4 := by
          change arcsin (√(min (1 / 2) q)) = π / 4
          rw [min_eq_left h.le, ← hsin_sq_quarter, sqrt_sq (hsin hπ le_rfl).le,
            arcsin_sin' hquarter]
        linarith only [heq, hx.1, hx.2]
      have hsq : q ≤ sin x ^ 2 := calc
        q = sin a ^ 2 := by rw [hsa, min_eq_right hq]
        _ ≤ sin x ^ 2 := hsin_sq_mono ha hx.1.le hx.2.le
      exact div_nonneg (mul_nonneg hscale.le (sub_nonneg.mpr hsq)) (sq_nonneg _)
  exact ⟨ha, ha', fun α hα hα' => hmin (show α ∈ Ioc 0 (π / 4) from ⟨hα, hα'⟩)⟩

theorem OMA.solution : type_of% @OMA.S_mo_314558.main := by
  refine ⟨?_, lateral_projection, cost_minimum, ?_, ?_⟩
  · intro v w
    simp only [abs_eq_max_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [← max_add_add_right, ← max_add_add_left, ← max_add_add_left]
    ac_rfl
  · intro d a hd ha ha'
    have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
    have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hs₂ : 0 < sin (2 * a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have hc₂ : 0 ≤ cos (2 * a) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
    let v := d / sin (2 * a)
    have hv : 0 ≤ v := (div_pos hd hs₂).le
    refine ⟨v, -(v * cos (2 * a)), by ring, div_mul_cancel₀ _ hs₂.ne', ?_⟩
    rw [abs_neg, abs_of_nonneg hv, abs_of_nonneg (mul_nonneg hv hc₂)]
    dsimp [v]
    rw [sin_two_mul, cos_two_mul]
    field_simp [hs.ne', hc.ne']
    ring
  · intro V b d T turnVar length hb hd hbudget hcases
    have hbound (a : ℝ) (ha : 0 < a) (ha' : a ≤ π / 4)
        (hturn : 4 * a ≤ turnVar) (hlength : d * (cos a / sin a) ≤ length) :
        sidewaysCost b d (bestHalfAngle b d) ≤ V * T := calc
      sidewaysCost b d (bestHalfAngle b d) ≤ sidewaysCost b d a :=
        (cost_minimum b d hb hd).2.2 a ha ha'
      _ ≤ length + b * turnVar := by
        have h := mul_le_mul_of_nonneg_left hturn hb.le
        unfold sidewaysCost
        linarith
      _ ≤ V * T := hbudget
    rcases hcases with ⟨hturn, hlength⟩ | ⟨a, ha, ha', hturn, hlength⟩
    · refine hbound (π / 4) (by positivity) le_rfl (by linarith) ?_
      rwa [cos_pi_div_four, sin_pi_div_four, div_self (by positivity : √(2 : ℝ) / 2 ≠ 0),
        mul_one]
    · exact hbound a ha ha' hturn hlength
