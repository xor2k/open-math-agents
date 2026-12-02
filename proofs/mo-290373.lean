import OMAStatements.S_mo_290373
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro α _ μ _ f g M θ hM hθ0 hθ1 hf hg hfM hgM hf2 hg2 hfg
  have hI : ∀ h : α → ℝ, Measurable h → ∀ C : ℝ, (∀ x, |h x| ≤ C) → Integrable h μ :=
    fun h hm C hC => Integrable.of_bound hm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
  have sqb : ∀ (h : α → ℝ), (∀ x, |h x| ≤ M) → ∀ x, h x ^ 2 ≤ M ^ 2 := fun h hh x => by
    have := hh x
    nlinarith [abs_nonneg (h x), sq_abs (h x)]
  have iF2 : Integrable (fun x => f x ^ 2) μ :=
    hI _ (hf.pow_const 2) (M ^ 2) (fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact sqb f hfM x)
  have iG2 : Integrable (fun x => g x ^ 2) μ :=
    hI _ (hg.pow_const 2) (M ^ 2) (fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact sqb g hgM x)
  have iFG : Integrable (fun x => (f x * g x) ^ 2) μ :=
    hI _ ((hf.mul hg).pow_const 2) (M ^ 2 * M ^ 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul (sqb f hfM x) (sqb g hgM x) (sq_nonneg _) (sq_nonneg _))
  have iAf : Integrable (fun x => |f x|) μ := hI _ hf.abs M (fun x => by simpa using hfM x)
  have iAg : Integrable (fun x => |g x|) μ := hI _ hg.abs M (fun x => by simpa using hgM x)
  have iAfg : Integrable (fun x => |f x + g x|) μ :=
    hI _ (hf.add hg).abs (M + M) (fun x => by
      rw [abs_abs]
      exact (abs_add_le _ _).trans (add_le_add (hfM x) (hgM x)))
  have M1 : 1 ≤ M := by
    have h1 : ∫ x, f x ^ 2 ∂μ ≤ ∫ x, M ^ 2 ∂μ :=
      integral_mono iF2 (integrable_const _) (sqb f hfM)
    simp [hf2] at h1
    have := abs_of_pos hM
    linarith
  have step1 : ∫ x, |f x| ∂μ ≤ 1 := by
    have : ∫ x, |f x| ∂μ ≤ ∫ x, (1 / 2 + (1 / 2) * f x ^ 2) ∂μ :=
      integral_mono iAf ((integrable_const _).add (iF2.const_mul _)) (fun x => by
        simp only
        nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x)])
    rw [integral_add (integrable_const _) (iF2.const_mul _), integral_const_mul, hf2] at this
    simp at this
    linarith
  have step2 : ∫ x, |g x| ∂μ ≤ 1 := by
    have : ∫ x, |g x| ∂μ ≤ ∫ x, (1 / 2 + (1 / 2) * g x ^ 2) ∂μ :=
      integral_mono iAg ((integrable_const _).add (iG2.const_mul _)) (fun x => by
        simp only
        nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)])
    rw [integral_add (integrable_const _) (iG2.const_mul _), integral_const_mul, hg2] at this
    simp at this
    linarith
  have step3 : (1 - θ) / (2 * M) ≤ ∫ x, |f x + g x| ∂μ := by
    have hint : Integrable (fun x => (f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2) / (2 * M)) μ :=
      (((iF2.add iG2).sub (integrable_const _)).sub iFG).div_const _
    have h1 : ∫ x, (f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2) / (2 * M) ∂μ ≤ ∫ x, |f x + g x| ∂μ :=
      integral_mono hint iAfg (fun x => by
        simp only
        rw [div_le_iff₀ (by linarith)]
        have a1 := hfM x
        have a2 := hgM x
        have a3 : |f x + g x| ≤ 2 * M := by
          calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
            _ ≤ 2 * M := by linarith
        have a4 : (f x + g x) ^ 2 ≤ 2 * M * |f x + g x| := by
          rw [← sq_abs (f x + g x), sq]
          exact mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
        nlinarith [sq_nonneg (f x * g x + 1)])
    have i1 : Integrable (fun x => f x ^ 2 + g x ^ 2) μ := iF2.add iG2
    have i2 : Integrable (fun x => f x ^ 2 + g x ^ 2 - 1) μ := i1.sub (integrable_const _)
    rw [integral_div, integral_sub i2 iFG,
      integral_sub i1 (integrable_const _), integral_add iF2 iG2, hf2, hg2] at h1
    simp at h1
    refine le_trans ?_ h1
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hc : (1 - θ) / (4 * M ^ 2) * (∫ x, |f x| ∂μ + ∫ x, |g x| ∂μ) ≤ (1 - θ) / (2 * M) := by
    have hpos : 0 < 4 * M ^ 2 := by positivity
    have h1 : (1 - θ) / (4 * M ^ 2) * (∫ x, |f x| ∂μ + ∫ x, |g x| ∂μ) ≤ (1 - θ) / (4 * M ^ 2) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hpos.le)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1.le) (sub_nonneg.2 M1), sq_nonneg M, mul_nonneg (sub_nonneg.2 hθ1.le) (mul_nonneg (by linarith : (0:ℝ) ≤ M) (sub_nonneg.2 M1))]
  exact hc.trans step3
