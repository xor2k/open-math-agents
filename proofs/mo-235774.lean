import OMAStatements.S_mo_235774

open MeasureTheory OMA.S_mo_235774

private noncomputable def polynomial (a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  a * x.1 ^ 2 + b * x.1

private theorem contDiff_polynomial (a b : ℝ) : ContDiff ℝ ⊤ (polynomial a b) := by
  unfold polynomial
  fun_prop

private theorem grad_polynomial (a b : ℝ) (i : Fin 2) :
    gradComponent (polynomial a b) i =
      fun x ↦ if i = 0 then (2 * a) * x.1 + b else 0 := by
  funext x
  by_cases hi : i = 0
  · simp only [gradComponent, hi, if_pos, polynomial]
    rw [deriv_fun_add
      (f := fun t : ℝ ↦ a * t ^ 2) (g := fun t : ℝ ↦ b * t)
      (by fun_prop) (by fun_prop), deriv_const_mul_field,
      deriv_pow_field, deriv_const_mul_id]
    norm_num
    ring
  · simp [gradComponent, hi, polynomial]

private theorem hessian_polynomial (a b : ℝ) (x : ℝ × ℝ) (i j : Fin 2) :
    hessian (polynomial a b) x i j = if i = 0 ∧ j = 0 then 2 * a else 0 := by
  change gradComponent (gradComponent (polynomial a b) j) i x = _
  rw [grad_polynomial]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [gradComponent, hi, hj, deriv_add_const, deriv_const_mul_id]

private theorem integral_gaussian_plane :
    (∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) = Real.pi := by
  simp_rw [neg_add, Real.exp_add]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (fun t : ℝ ↦ Real.exp (-(t ^ 2)))]
  have h : (∫ t : ℝ, Real.exp (-(t ^ 2))) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [h, Real.mul_self_sqrt Real.pi_pos.le]

/-- The gradient outer product in Jeff Witz's Gauss–Newton observation
(https://mathoverflow.net/questions/235774) is invariant under negating the image.
An affine term can change this product while preserving the Hessian. -/
theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  constructor
  · refine ⟨polynomial 1 0, polynomial (-1) 0, contDiff_polynomial _ _,
      contDiff_polynomial _ _, ?_, ?_⟩
    · have hgrad (i : Fin 2) (x : ℝ × ℝ) :
          gradComponent (polynomial (-1) 0) i x = -gradComponent (polynomial 1 0) i x := by
        by_cases hi : i = 0 <;> simp [grad_polynomial, hi]
      intro x
      ext i j
      simp only [structureTensor, hgrad, neg_mul_neg]
    · norm_num [Matrix.trace, Fin.sum_univ_two, hessian_polynomial]
  · refine ⟨polynomial 0 1, polynomial 0 0, contDiff_polynomial _ _,
      contDiff_polynomial _ _, ?_, ?_⟩
    · intro x
      ext i j
      simp [hessian_polynomial]
    · simp [Matrix.trace, Fin.sum_univ_two, structureTensor, grad_polynomial, -neg_add_rev,
        integral_gaussian_plane, Real.pi_ne_zero]
