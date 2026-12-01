import OMAStatements.S_mo_326694

open OMA.S_mo_326694 InnerProductSpace Module

/-- The Hessian is determined by its energy pairing, as in DCM's comment on
https://mathoverflow.net/questions/326694. -/
theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hderiv A
  have hpair (x y : E) : inner ℝ (A x) y = inner ℝ x y + B x y := by
    change inner ℝ (x + (energyRiesz E).symm (B x)) y = _
    rw [inner_add_left]
    congr 1
    exact toDual_symm_apply
  refine ⟨?_, ?_, hpair, ?_⟩
  · let R := (energyRiesz E).symm.toContinuousLinearMap
    have hcomp : R.comp ((energyRiesz E).toContinuousLinearMap + B) = A := by
      apply ContinuousLinearMap.ext
      intro x
      change R (energyRiesz E x + B x) = x + R (B x)
      rw [map_add]
      exact congrArg (· + R (B x)) ((energyRiesz E).symm_apply_apply x)
    rw [← hcomp]
    exact R.hasFDerivAt.comp u hderiv
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change inner ℝ (A x) y = inner ℝ x (A y)
    rw [real_inner_comm (A y) x, hpair, hpair, real_inner_comm y x, hB x y]
  · intro F _ _ _ J M hM
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [hpair, hM]
    change _ = inner ℝ (x + J.adjoint (M (J x))) y
    rw [inner_add_left, J.adjoint_inner_left]
