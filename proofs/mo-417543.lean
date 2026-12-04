import OMAStatements.S_mo_417543

open OMA.S_mo_417543

theorem OMA.solution : type_of% @OMA.S_mo_417543.main := by
  intro n F x hF hx
  let g := fun y => ‖gradient F y‖
  let ν := fun y => (g y)⁻¹ • gradient F y
  change divField (fun y => (g y ^ 2)⁻¹ • gradient F y) x =
    divField ν x / g x - fderiv ℝ g x (ν x) / g x ^ 2
  have hg : DifferentiableAt ℝ g x := hF.norm ℝ hx
  have hgn : g x ≠ 0 := norm_ne_zero_iff.mpr hx
  have hi := (hasDerivAt_inv hgn).comp_hasFDerivAt x hg.hasFDerivAt
  have hν : DifferentiableAt ℝ ν x := hi.differentiableAt.smul hF
  have hprod := hi.smul hν.hasFDerivAt
  have heq : (fun y => (g y ^ 2)⁻¹ • gradient F y) =
      ((fun y : ℝ => y⁻¹) ∘ g) • ν := by
    funext y
    simp [ν, smul_smul, pow_two]
  rw [heq]
  unfold divField
  rw [hprod.fderiv]
  simp [div_eq_mul_inv, sub_eq_add_neg, mul_comm]
