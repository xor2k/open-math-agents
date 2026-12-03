import OMAStatements.S_mo_431639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have key : ∀ (a b : ℝ) (t : ℝ), HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      ((a*lam) * Real.exp (lam*t) + (b*(-lam)) * Real.exp (-lam*t)) t := by
    intro a b t
    have e1 := ((hasDerivAt_id' t).const_mul lam).exp.const_mul a
    have e2 := ((hasDerivAt_id' t).const_mul (-lam)).exp.const_mul b
    have := e1.fun_add e2
    exact this.congr_deriv (by ring)
  have h2 : deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) =
      fun t => (a*lam) * Real.exp (lam*t) + (b*(-lam)) * Real.exp (-lam*t) :=
    funext fun t => (key a b t).deriv
  rw [h2, (key (a*lam) (b*(-lam)) x).deriv]
  ring
