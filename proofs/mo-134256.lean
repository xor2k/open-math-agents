import OMAStatements.S_mo_134256

open MeasureTheory

private theorem schwartz_conj_integration_by_parts (f g : SchwartzMap ℝ ℂ) :
    (∫ x : ℝ, star (f x) * deriv (fun y => g y) x) =
      -(∫ x : ℝ, star (deriv (fun y => f y) x) * g x) := by
  have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul
    (f.postcompCLM Complex.conjCLE.toContinuousLinearMap) g
  change (∫ x : ℝ, star (f x) * deriv (fun y => g y) x) =
    -(∫ x : ℝ, deriv (fun y => star (f y)) x * g x) at h
  simpa only [deriv.star] using h

theorem OMA.solution : type_of% @OMA.S_mo_134256.main := by
  refine ⟨schwartz_conj_integration_by_parts, ?_⟩
  intro ψ
  exact schwartz_conj_integration_by_parts ψ (SchwartzMap.derivCLM ℝ ℂ ψ)
