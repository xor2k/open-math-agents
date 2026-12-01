import OMAStatements.S_arxiv_2304_04823

namespace OMA.P_arxiv_2304_04823

open MeasureTheory Set OMA.S_arxiv_2304_04823

-- The quotient-rule calculation for tanh also appears in mo-184460.
private theorem hasDerivAt_tanh_sechSq (x : ℝ) :
    HasDerivAt Real.tanh (sechSq x) x := by
  have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [show Real.tanh = (fun y => Real.sinh y / Real.cosh y) from
    funext Real.tanh_eq_sinh_div_cosh]
  simpa only [sechSq, ← pow_two, Real.cosh_sq_sub_sinh_sq] using h

private theorem sechSq_eq_one_sub_tanh_sq (x : ℝ) :
    sechSq x = 1 - Real.tanh x ^ 2 := by
  rw [sechSq, Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp [(Real.cosh_pos x).ne']
  linarith only [Real.cosh_sq_sub_sinh_sq x]

private theorem tanh_substitution (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun x => sechSq x * g (Real.tanh x)) ∧
      (∫ x, sechSq x * g (Real.tanh x)) = ∫ t in (-1 : ℝ)..1, g t := by
  have hderiv (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt Real.tanh (sechSq x) univ x :=
    (hasDerivAt_tanh_sechSq x).hasDerivWithinAt
  have hnonneg (x : ℝ) : 0 ≤ sechSq x := by unfold sechSq; positivity
  have himage := Real.tanh_bijOn.image_eq
  have hint : IntegrableOn g (Real.tanh '' univ) := by
    rw [himage]
    exact hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  constructor
  · simpa only [integrableOn_univ, abs_of_nonneg (hnonneg _), smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv
        Real.tanh_injective.injOn g).mp hint
  · rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, ← himage]
    simpa only [setIntegral_univ, abs_of_nonneg (hnonneg _), smul_eq_mul] using
      (integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
        Real.tanh_injective.injOn g).symm

private theorem integral_even_quartic (a b c : ℝ) :
    (∫ t in (-1 : ℝ)..1, a + b * t ^ 2 + c * t ^ 4) =
      2 * a + (2 / 3) * b + (2 / 5) * c := by
  have h₂ : IntervalIntegrable (fun t : ℝ => b * t ^ 2) volume (-1) 1 :=
    (show Continuous (fun t : ℝ => b * t ^ 2) by fun_prop).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun t : ℝ => c * t ^ 4) volume (-1) 1 :=
    (show Continuous (fun t : ℝ => c * t ^ 4) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h₂) h₄,
    intervalIntegral.integral_add intervalIntegrable_const h₂, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num [smul_eq_mul]
  ring

end OMA.P_arxiv_2304_04823

open OMA.S_arxiv_2304_04823 OMA.P_arxiv_2304_04823

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro ε
  let a : ℝ := -1 / 2 - ε ^ 2 / 2 + ε ^ 4
  let b : ℝ := (3 / 2) * ε ^ 2 - 6 * ε ^ 4
  let c : ℝ := 9 * ε ^ 4
  let p : ℝ → ℝ := fun t => a + b * t ^ 2 + c * t ^ 4
  have hform : indexIntegrand ε = fun x => sechSq x * p (Real.tanh x) := by
    funext x
    unfold indexIntegrand
    simp only [p, a, b, c, sechSq_eq_one_sub_tanh_sq]
    ring
  rw [hform]
  obtain ⟨hint, hval⟩ := tanh_substitution p (by dsimp only [p]; fun_prop)
  refine ⟨hint, hval.trans ?_⟩
  dsimp only [p]
  rw [integral_even_quartic]
  dsimp only [a, b, c]
  ring
