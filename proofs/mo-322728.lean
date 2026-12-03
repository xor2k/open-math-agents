import OMAStatements.S_mo_322728
import Mathlib

open MeasureTheory ProbabilityTheory

namespace H322728

lemma pdf_mul (c x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2)
    = (√(2 * Real.pi))⁻¹ * Real.exp (-(1/2 - c) * x ^ 2) := by
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  · simp
  · push_cast; ring

lemma oneD_int (c : ℝ) (hc : c < 1/2) :
    Integrable (fun x => Real.exp (c * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, pdf_mul]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

lemma oneD_eq (c : ℝ) :
    ∫ x, Real.exp (c * x ^ 2) ∂(gaussianReal 0 1) = √(Real.pi / (1/2 - c)) / √(2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, pdf_mul]
  rw [integral_const_mul, integral_gaussian]
  ring

lemma fp_eq (d : ℕ) (δ p : ℝ) (x : Fin d → ℝ) :
    Real.exp (δ * ∑ i, (x i)^2) ^ p = ∏ i, Real.exp ((p * δ) * (x i)^2) := by
  rw [← Real.exp_mul, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

end H322728

theorem OMA.solution : type_of% @OMA.S_mo_322728.main := by
  intro d δ p q hδ hpq hpd μ a ham ha
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hfm : Continuous (fun x : Fin d → ℝ => Real.exp (δ * ∑ i, (x i)^2)) := by fun_prop
  have hint : Integrable (fun x : Fin d → ℝ => ∏ i, Real.exp ((p * δ) * (x i)^2)) μ :=
    Integrable.fintype_prod (f := fun _ y => Real.exp ((p * δ) * y^2))
      (fun _ => H322728.oneD_int _ hpd)
  have hMf : MemLp (fun x : Fin d → ℝ => Real.exp (δ * ∑ i, (x i)^2)) (ENNReal.ofReal p) μ := by
    refine (integrable_norm_rpow_iff hfm.aestronglyMeasurable (by simp; linarith) (by simp)).1 ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
    refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [H322728.fp_eq]
  have hMa : MemLp a (ENNReal.ofReal q) μ :=
    MemLp.of_bound ham 1 (ha.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le) (ha.mono fun x hx => hx.1) hMf hMa
  have hI : ∫ x, Real.exp (δ * ∑ i, (x i)^2) ^ p ∂μ
      = (Real.sqrt (Real.pi / (1 / 2 - p * δ)) / Real.sqrt (2 * Real.pi)) ^ d := by
    simp only [H322728.fp_eq]
    rw [integral_fintype_prod_eq_prod (f := fun _ y => Real.exp ((p * δ) * y^2))]
    simp only [H322728.oneD_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hI] at hH
  refine hH.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Real.rpow_le_rpow (integral_nonneg_of_ae (ha.mono fun x hx => Real.rpow_nonneg hx.1 _)) ?_
    (by have := hpq.symm.pos; positivity)
  have hMa1 : MemLp a 1 μ := MemLp.of_bound ham 1 (ha.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  refine integral_mono_ae ?_ (memLp_one_iff_integrable.1 hMa1) (ha.mono fun x hx => ?_)
  · refine memLp_one_iff_integrable.1 (MemLp.of_bound
      ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable ham) 1 ?_)
    refine ha.mono fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact Real.rpow_le_one hx.1 hx.2 (by linarith)
  · have := Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one hq.le
    simpa using this
