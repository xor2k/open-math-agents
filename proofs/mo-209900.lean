import OMAStatements.S_mo_209900
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

open OMA.S_mo_209900

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hDeriv hLim hUniform
  have hAbs : HasDerivAt (abs : ℝ → ℝ) (g 0) 0 := by
    refine hasDerivAt_of_tendstoUniformlyOnFilter (f := F) hUniform ?_ ?_
    · exact Filter.Eventually.of_forall (fun p => hDeriv p.1 p.2)
    · exact Filter.Eventually.of_forall hLim
  exact not_differentiableAt_abs_zero hAbs.differentiableAt
