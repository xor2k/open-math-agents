import OMAStatements.S_arxiv_2108_11612
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv]
  let f : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * |x| ^ q
  change ∫ x, f x = _
  have hf_int_meas : Integrable (fun x : ℝ => |x| ^ q) (gaussianReal 0 1) := by
    have hmem : MemLp id (ENNReal.ofReal q) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' (ENNReal.ofReal q) ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hmem.integrable_norm_rpow (by positivity) (by simp)
  have hf_int : Integrable f := by
    rw [gaussianReal_of_var_ne_zero 0 hv] at hf_int_meas
    have h1 := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf_int_meas
    refine h1.congr (ae_of_all _ fun x => ?_)
    simp [f, toReal_gaussianPDF, mul_comm]
  have h_neg : ∫ x in Set.Iic 0, f x = ∫ x in Set.Ioi 0, f x := by
    calc ∫ x in Set.Iic 0, f x
        = ∫ x in Set.Ioi 0, f (-x) := by
          simpa [f] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
      _ = ∫ x in Set.Ioi 0, f x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          simp [f, gaussianPDFReal, abs_neg]
  have h_split : ∫ x, f x = 2 * ∫ x in Set.Ioi 0, f x := by
    rw [← integral_add_compl (s := Set.Ioi 0) measurableSet_Ioi hf_int,
      Set.compl_Ioi, h_neg, two_mul]
  rw [h_split]
  have h_Ioi : ∫ x in Set.Ioi 0, f x =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in Set.Ioi 0, x ^ q * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    simp only [f, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, abs_of_pos hx0]
    ring_nf
  rw [h_Ioi]
  have h_sub : ∫ t in Set.Ioi 0, t ^ ((q + 1) / 2 - 1) * Real.exp (-(1 / 2 * t)) =
      2 * ∫ x in Set.Ioi 0, x ^ q * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← integral_comp_rpow_Ioi_of_pos zero_lt_two
      (g := fun t => t ^ ((q + 1) / 2 - 1) * Real.exp (-(1 / 2 * t)))]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hpow : (x ^ (2 : ℝ)) ^ ((q + 1) / 2 - 1) = x ^ (q - 1) := by
      rw [← Real.rpow_mul hx0.le]
      congr 1
      ring
    have hxp : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two x
    rw [smul_eq_mul, hpow, hxp]
    have hmul : x ^ (2 - 1 : ℝ) * x ^ (q - 1) = x ^ q := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    calc (2 * x ^ (2 - 1 : ℝ)) * (x ^ (q - 1) * Real.exp (-(1 / 2 * x ^ 2)))
        = 2 * ((x ^ (2 - 1 : ℝ) * x ^ (q - 1)) * Real.exp (-(1 / 2 * x ^ 2))) := by ring
      _ = 2 * (x ^ q * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by rw [hmul]; ring_nf
  have h_gamma : ∫ t in Set.Ioi 0, t ^ ((q + 1) / 2 - 1) * Real.exp (-(1 / 2 * t)) =
      (1 / (1 / 2 : ℝ)) ^ ((q + 1) / 2) * Real.Gamma ((q + 1) / 2) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (by norm_num)
  have h_int_x : ∫ x in Set.Ioi 0, x ^ q * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      (1 / 2 : ℝ) * ((2 : ℝ) ^ ((q + 1) / 2) * Real.Gamma ((q + 1) / 2)) := by
    have h1 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
    rw [h1] at h_gamma
    linarith
  rw [h_int_x]
  have h_sqrt : Real.sqrt (2 * Real.pi) = (2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow]
  rw [h_sqrt]
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((q + 1) / 2) = (2 : ℝ) ^ (q / 2) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  calc 2 * (((2 : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi)⁻¹ *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ ((q + 1) / 2) * Real.Gamma ((q + 1) / 2))))
      = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ ((q + 1) / 2) / Real.sqrt Real.pi *
          Real.Gamma ((q + 1) / 2) := by ring
    _ = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((q + 1) / 2)) / Real.sqrt Real.pi *
          Real.Gamma ((q + 1) / 2) := by rw [← Real.rpow_neg (by norm_num)]
    _ = (2 : ℝ) ^ (q / 2) / Real.sqrt Real.pi * Real.Gamma ((q + 1) / 2) := by rw [h2pow]
