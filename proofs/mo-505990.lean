import OMAStatements.S_mo_505990

open OMA.S_mo_505990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro identity
  let f : ℝ → ℝ := fun x => 2 + Real.cos x
  have smooth : ContDiff ℝ ⊤ f := contDiff_const.add Real.contDiff_cos
  have periodic : Function.Periodic f (2 * Real.pi) := by
    intro x
    simp [f, Real.cos_add_two_pi]
  have positive (x : ℝ) : 0 < f x := by
    change 0 < 2 + Real.cos x
    linarith [Real.neg_one_le_cos x]
  have firstDerivative : deriv f = fun x => -Real.sin x := by
    rw [show deriv f = deriv Real.cos from deriv_const_add' 2, Real.deriv_cos']
  have firstAtZero : deriv f 0 = 0 := by
    simp [firstDerivative]
  have secondAtZero : deriv (deriv f) 0 = -1 := by
    simp [firstDerivative]
  have leeCoefficient : (fun x => f x * thetaX f x) = deriv f := by
    funext x
    exact mul_div_cancel₀ (deriv f x) (positive x).ne'
  have valueAtZero : f 0 = 3 := by
    norm_num [f]
  have atZero := identity f smooth periodic positive 0
  rw [ddCtop, codiffLee, leeCoefficient, thetaX, secondAtZero, firstAtZero, valueAtZero]
    at atZero
  norm_num at atZero
