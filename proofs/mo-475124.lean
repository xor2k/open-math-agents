import OMAStatements.S_mo_475124

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_475124.main := by
  intro μ v
  let P := gaussianReal μ v
  have hP : P.map id = gaussianReal μ v := by simp [P]
  have hExp : (0 : ℝ) ∈ interior (integrableExpSet id P) := by simp [P]
  have hCGF : cgf id P = fun t : ℝ => μ * t + (v : ℝ) * t ^ 2 / 2 :=
    funext (cgf_gaussianReal hP)
  have hDeriv : deriv (cgf id P) = fun t : ℝ => μ + (v : ℝ) * t := by
    rw [hCGF]
    ext t
    rw [deriv_fun_add (by fun_prop) (by fun_prop), deriv_div_const,
      deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop)]
    simp
    ring
  have hMean : deriv (cgf id P) 0 = ∫ x, id x ∂P := by
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, div_one] using deriv_cgf_zero hExp
  have hVar : iteratedDeriv 2 (cgf id P) 0 = variance id P := by
    rw [iteratedDeriv_two_cgf_eq_integral hExp, hMean, variance_eq_integral (by fun_prop)]
    simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero, div_one]
  constructor
  · change (∫ x, id x ∂P) = μ
    rw [← hMean, hDeriv]
    simp only [mul_zero, add_zero]
  · change variance id P = (v : ℝ)
    rw [← hVar, iteratedDeriv_succ, iteratedDeriv_one, hDeriv,
      deriv_fun_add (by fun_prop) (by fun_prop), deriv_const_mul _ (by fun_prop)]
    simp
