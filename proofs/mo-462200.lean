import OMAStatements.S_mo_462200
import Mathlib

namespace H462200
open OMA.S_mo_462200 Complex

lemma integrand (h : ℝ) (hh : 0 < h) (y : ℝ) :
    star (packet 1 1 h y) * state (fun y => Real.exp (-y ^ 2)) (Polynomial.X ^ 2) h y =
      (coeff h : ℂ) * cexp ((-1 - (Real.pi:ℂ) / h + I * Real.pi / h) * y ^ 2 + (2 * Real.pi / h - 2 * Real.pi * I / h) * y + (-Real.pi / h)) := by
  simp only [packet, state, star_mul', Polynomial.eval_pow, Polynomial.eval_X]
  simp only [Complex.star_def]
  rw [← Complex.exp_conj, ← Complex.exp_conj]
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_exp]
  rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

lemma formula (h : ℝ) (hh : 0 < h) :
    overlap (fun y => Real.exp (-y ^ 2)) (Polynomial.X ^ 2) 1 1 h =
      (coeff h : ℂ) * ((Real.pi / -(-1 - (Real.pi:ℂ) / h + I * Real.pi / h)) ^ (1 / 2 : ℂ) *
        cexp ((-Real.pi / h) - (2 * Real.pi / h - 2 * Real.pi * I / h) ^ 2 /
          (4 * (-1 - (Real.pi:ℂ) / h + I * Real.pi / h)))) := by
  unfold overlap
  simp_rw [integrand h hh]
  rw [MeasureTheory.integral_const_mul, integral_cexp_quadratic]
  have : ((Real.pi:ℂ) / h).re = Real.pi / h := by
    rw [← Complex.ofReal_div]; exact Complex.ofReal_re _
  have h2 : (I * (Real.pi:ℂ) / h).re = 0 := by
    rw [mul_div_assoc, ← Complex.ofReal_div]; simp
  simp only [Complex.add_re, Complex.sub_re, h2, this, Complex.neg_re, Complex.one_re]
  have : 0 < Real.pi / h := by positivity
  linarith

lemma re_E (h : ℝ) (hh : 0 < h) :
    ((-Real.pi / h) - (2 * Real.pi / h - 2 * Real.pi * I / h) ^ 2 /
          (4 * (-1 - (Real.pi:ℂ) / h + I * Real.pi / h))) =
      ((-Real.pi * (h + 2 * Real.pi) / ((h + Real.pi) ^ 2 + Real.pi ^ 2) : ℝ) : ℂ) +
        I * ((-2 * Real.pi ^ 2 * (h + Real.pi) / (h * ((h + Real.pi) ^ 2 + Real.pi ^ 2)) : ℝ) : ℂ) := by
  have hN : ((h + Real.pi) ^ 2 + Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (-1 - (Real.pi:ℂ) / h + I * Real.pi / h) ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    have hre : ((Real.pi:ℂ) / h).re = Real.pi / h := by
      rw [← Complex.ofReal_div]; exact Complex.ofReal_re _
    have h2 : (I * (Real.pi:ℂ) / h).re = 0 := by
      rw [mul_div_assoc, ← Complex.ofReal_div]; simp
    simp only [Complex.add_re, Complex.sub_re, h2, hre, Complex.neg_re, Complex.one_re, Complex.zero_re] at this
    have : 0 < Real.pi / h := by positivity
    linarith
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hN' : ((h:ℂ) + Real.pi) ^ 2 + (Real.pi:ℂ) ^ 2 ≠ 0 := by exact_mod_cast hN
  have hb' : (-(h:ℂ) - Real.pi + I * Real.pi) ≠ 0 := by
    intro e; apply hb; field_simp; linear_combination e
  have hb'' : (-(h:ℂ) - Real.pi + Real.pi * I) ≠ 0 := by
    intro e; apply hb'; linear_combination e
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma dsq_ge : (1:ℝ) / 5 ≤ dsq (Polynomial.X ^ 2) 1 1 := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  simp
  nlinarith [sq_nonneg (x - 3 / 5)]

end H462200

open OMA.S_mo_462200 H462200 Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200.main) := by
  intro H
  obtain ⟨F, C1, C2, hF, hC1, hC2, hb⟩ := H (fun y => Real.exp (-y ^ 2)) (Polynomial.X ^ 2)
    (by fun_prop) ⟨Real.exp 1, 1, Real.exp_pos 1, one_pos, fun x => by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]⟩
  have low : ∀ h : ℝ, 0 < h → h ≤ 1 →
      h / 30 ≤ ‖overlap (fun y => Real.exp (-y ^ 2)) (Polynomial.X ^ 2) 1 1 h‖ := by
    intro h hh h1
    rw [formula h hh, re_E h hh]
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_mul, norm_mul, Complex.norm_cpow_real, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hco : 0 ≤ coeff h := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg hco]
    have hc1 : 1 ≤ coeff h := by
      have : 1 ≤ Real.sqrt (2 / h) := by
        rw [Real.one_le_sqrt]; rw [le_div_iff₀ hh]; linarith
      have := Real.sqrt_le_sqrt this
      rwa [Real.sqrt_one] at this
    have hpi := Real.pi_gt_three
    have hbn : ‖(-1 - (Real.pi:ℂ) / h + I * Real.pi / h)‖ ≤ 1 + Real.pi / h + Real.pi / h := by
      have e1 : ‖((Real.pi:ℂ) / h)‖ = Real.pi / h := by
        rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e2 : ‖(I * (Real.pi:ℂ) / h)‖ = Real.pi / h := by
        rw [mul_div_assoc, norm_mul, Complex.norm_I, one_mul, e1]
      calc _ ≤ ‖(-1 - (Real.pi:ℂ) / h)‖ + ‖(I * (Real.pi:ℂ) / h)‖ := norm_add_le _ _
        _ ≤ ‖(-1 : ℂ)‖ + ‖((Real.pi:ℂ) / h)‖ + ‖(I * (Real.pi:ℂ) / h)‖ := by
          gcongr; exact norm_sub_le _ _
        _ = _ := by rw [e1, e2, norm_neg, norm_one]
    have hbpos : 0 < ‖(-1 - (Real.pi:ℂ) / h + I * Real.pi / h)‖ := by
      apply norm_pos_iff.2
      intro e
      have := congrArg Complex.re e
      have hre : ((Real.pi:ℂ) / h).re = Real.pi / h := by
        rw [← Complex.ofReal_div]; exact Complex.ofReal_re _
      have h2 : (I * (Real.pi:ℂ) / h).re = 0 := by
        rw [mul_div_assoc, ← Complex.ofReal_div]; simp
      simp only [Complex.add_re, Complex.sub_re, h2, hre, Complex.neg_re, Complex.one_re,
        Complex.zero_re] at this
      have : 0 < Real.pi / h := by positivity
      linarith
    have hA : h / 3 ≤ ‖(Real.pi:ℂ) / -(-1 - (Real.pi:ℂ) / h + I * Real.pi / h)‖ := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        le_div_iff₀ hbpos]
      have : h * (1 + Real.pi / h + Real.pi / h) = h + 2 * Real.pi := by field_simp; ring
      nlinarith
    have hA2 : h / 3 ≤ ‖(Real.pi:ℂ) / -(-1 - (Real.pi:ℂ) / h + I * Real.pi / h)‖ ^ (1 / 2 : ℝ) :=
      (Real.self_le_rpow_of_le_one (by positivity) (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow (by positivity) hA (by norm_num))
    have hE : -2 ≤ -Real.pi * (h + 2 * Real.pi) / ((h + Real.pi) ^ 2 + Real.pi ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hexp : 1 / 10 ≤ Real.exp (-Real.pi * (h + 2 * Real.pi) / ((h + Real.pi) ^ 2 + Real.pi ^ 2)) := by
      refine le_trans ?_ (Real.exp_le_exp.2 hE)
      have h9 := Real.exp_one_lt_d9
      have : Real.exp 2 < 10 := by
        rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 2) this.le
    calc h / 30 = 1 * ((h / 3) * (1 / 10)) := by ring
      _ ≤ _ := by gcongr
  set M := max (F 1) 1 with hM
  have up : ∀ h : ℝ, 0 < h → h ≤ 1 →
      h / 30 ≤ M / h ^ C1 * Real.exp (-(C2 / 5) / h) := by
    intro h hh h1
    refine (low h hh h1).trans ((hb 1 1 h hh h1).trans ?_)
    have hd := dsq_ge
    have hp : 0 < h ^ C1 := Real.rpow_pos_of_pos hh _
    apply mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hp.le) _ (by positivity)
      (div_nonneg (by positivity) hp.le)
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ hh.le
    nlinarith
  have ht := (tendsto_exp_mul_div_rpow_atTop (1 + C1) (C2 / 5) (by positivity)).eventually
    (Filter.eventually_gt_atTop (30 * M))
  obtain ⟨x, hx1, hx2⟩ := (ht.and (Filter.eventually_ge_atTop 1)).exists
  have hx0 : 0 < x := by linarith
  have hu := up x⁻¹ (inv_pos.2 hx0) (inv_le_one_of_one_le₀ hx2)
  rw [Real.inv_rpow hx0.le, div_inv_eq_mul, neg_div, div_inv_eq_mul] at hu
  set P := x ^ C1
  have hQ : x ^ (1 + C1) = x * P := by rw [Real.rpow_add hx0, Real.rpow_one]
  rw [hQ, lt_div_iff₀ (by positivity)] at hx1
  have e1 : Real.exp (-(C2 / 5 * x)) * Real.exp (C2 / 5 * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hEp := Real.exp_pos (C2 / 5 * x)
  have h3 := mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 30 * x * Real.exp (C2 / 5 * x))
  have e2 : x⁻¹ / 30 * (30 * x * Real.exp (C2 / 5 * x)) = Real.exp (C2 / 5 * x) := by
    field_simp
  have e3 : M * P * Real.exp (-(C2 / 5 * x)) * (30 * x * Real.exp (C2 / 5 * x)) = 30 * M * (x * P) := by
    linear_combination (30 * M * x * P) * e1
  rw [e2, e3] at h3
  linarith
