import OMAStatements.S_mo_55147
import Mathlib


namespace OMA.P_mo_55147
open Real ProbabilityTheory Set

theorem deriv_F (L u : ℝ) (hD : L ^ 2 + π ^ 2 ≠ 0) :
    HasDerivAt (fun u : ℝ => u * exp (L * u) * (L * sin (π * u) - π * cos (π * u)) / (L ^ 2 + π ^ 2)
      - exp (L * u) * ((L ^ 2 - π ^ 2) * sin (π * u) - 2 * L * π * cos (π * u)) / (L ^ 2 + π ^ 2) ^ 2)
      (u * sin (π * u) * exp (L * u)) u := by
  have hl : HasDerivAt (fun u : ℝ => L * u) L u := by simpa using (hasDerivAt_id' u).const_mul L
  have hp : HasDerivAt (fun u : ℝ => π * u) π u := by simpa using (hasDerivAt_id' u).const_mul π
  have he := hl.exp
  have hs := hp.sin
  have hc := hp.cos
  have h1 := (((hasDerivAt_id' u).mul he).mul ((hs.const_mul L).sub (hc.const_mul π))).div_const
    (L ^ 2 + π ^ 2)
  have h2 := (he.mul ((hs.const_mul (L ^ 2 - π ^ 2)).sub (hc.const_mul (2 * L * π)))).div_const
    ((L ^ 2 + π ^ 2) ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem beta_eq (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    ProbabilityTheory.beta u (1 - u) = π / sin (π * u) := by
  unfold ProbabilityTheory.beta
  rw [show u + (1 - u) = 1 by ring, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub]

theorem beta21 : ProbabilityTheory.beta 2 1 = 1 / 2 := by
  unfold ProbabilityTheory.beta
  rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.Gamma_two, Real.Gamma_one,
    show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
  norm_num

end OMA.P_mo_55147

open Real ProbabilityTheory Set OMA.P_mo_55147 in
theorem OMA.solution : type_of% @OMA.S_mo_55147.main := by
  intro x hx L D
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hD : L ^ 2 + π ^ 2 ≠ 0 := by positivity
  have hL : L = Real.log x - Real.log (1 - x) := Real.log_div hx0.ne' (by linarith)
  have hcongr : EqOn (fun u => betaPDFReal u (1 - u) x * betaPDFReal 2 1 u)
      (fun u => 2 / (π * x) * (u * sin (π * u) * exp (L * u))) (uIcc 0 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · subst h0
      simp [betaPDFReal]
    rcases eq_or_lt_of_le hu.2 with h1 | h1
    · subst h1
      simp [betaPDFReal]
    simp only [betaPDFReal, if_pos (And.intro hx0 hx1), if_pos (And.intro h0 h1)]
    rw [beta_eq u h0 h1, beta21]
    have hsin : 0 < sin (π * u) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos (by linarith : (0:ℝ) < 1 - x),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show (1 : ℝ) - 1 = 0 by norm_num,
      Real.rpow_zero]
    have he : exp (Real.log x * (u - 1)) * exp (Real.log (1 - x) * (1 - u - 1)) =
        exp (L * u) / x := by
      rw [← Real.exp_add, hL, eq_div_iff hx0.ne']
      nth_rw 3 [← Real.exp_log hx0]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_assoc (1 / (π / sin (π * u))), he]
    field_simp
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => deriv_F L u hD)
      ((by fun_prop : Continuous fun u : ℝ => u * sin (π * u) * exp (L * u)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero,
    Real.exp_zero, zero_mul]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [show D = L ^ 2 + π ^ 2 from rfl]
  field_simp
  ring
