import OMAStatements.S_arxiv_2002_01790

namespace OMA.P_arxiv_2002_01790

open MeasureTheory ProbabilityTheory

private lemma standardGaussian_abs_mean :
    (∫ x : ℝ, |x| ∂gaussianReal 0 1) = (Real.sqrt (Real.pi / 2))⁻¹ := by
  have hhalf : (∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow
      (p := 2) (q := 1) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa [Real.rpow_natCast, Real.rpow_neg_one] using h
  have hsqrt : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
    rw [show 2 * Real.pi = 4 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  calc
    _ = ∫ x : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ *
        (|x| * Real.exp (-(1 / 2 : ℝ) * |x| ^ 2)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, sq_abs]
      rw [show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
      ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * 1) := by
      rw [integral_const_mul, integral_comp_abs (f := fun x ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)),
        hhalf]
    _ = _ := by
      rw [hsqrt, mul_inv]
      ring

end OMA.P_arxiv_2002_01790

open MeasureTheory ProbabilityTheory OMA.P_arxiv_2002_01790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K hK
  obtain ⟨b, hb⟩ := exists_ne (0 : F)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have h := hK 1 (fun _ _ ↦ b)
  simp only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, abs_mul, integral_mul_const] at h
  rw [integral_prod_mul (fun g : Fin 1 → ℝ ↦ |g 0|) (fun g : Fin 1 → ℝ ↦ |g 0|)] at h
  have h_eval {ι : Type} [Fintype ι] (i : ι) :
      (∫ g : ι → ℝ, |g i| ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)) =
        (Real.sqrt (Real.pi / 2))⁻¹ := by
    rw [integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i)
      (f := fun x : ℝ ↦ |x|) (by fun_prop), standardGaussian_abs_mean]
  rw [h_eval, h_eval] at h
  have hpi : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsqrt : 1 < Real.sqrt (Real.pi / 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hpi
  refine ⟨?_, hsqrt⟩
  let s := Real.sqrt (Real.pi / 2)
  have hs : 0 < s := zero_lt_one.trans hsqrt
  change s⁻¹ * ‖b‖ ≤ K * ((s⁻¹ * s⁻¹) * ‖b‖) at h
  have h' : s⁻¹ ≤ K * (s⁻¹ * s⁻¹) := by
    apply le_of_mul_le_mul_right ?_ hbpos
    simpa only [mul_assoc] using h
  change s ≤ K
  apply le_of_mul_le_mul_right ?_ (inv_pos.mpr hs)
  rw [mul_inv_cancel₀ hs.ne']
  apply le_of_mul_le_mul_right ?_ (inv_pos.mpr hs)
  simpa only [one_mul, mul_assoc] using h'
