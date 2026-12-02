import OMAStatements.S_mo_371999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) = fun t => -(a * Real.sin t) + b * Real.cos t := by
    funext t
    have := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    rw [show (fun t : ℝ => a * Real.cos t + b * Real.sin t) = (fun y => a * Real.cos y) + fun y => b * Real.sin y from rfl, this.deriv]; ring
  have h2 : deriv (deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t)) = fun t => -(a * Real.cos t) - b * Real.sin t := by
    rw [h1]; funext t
    have : HasDerivAt (fun y : ℝ => -(a * Real.sin y) + b * Real.cos y) (-(a * Real.cos t) + b * -Real.sin t) t := (((Real.hasDerivAt_sin t).const_mul a).neg).add ((Real.hasDerivAt_cos t).const_mul b)
    rw [this.deriv]; ring
  refine ⟨fun t => ?_, by simp, ?_⟩
  · rw [h2]; ring
  · rw [h1]; simp
