import OMAStatements.S_mo_438415
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open OMA.S_mo_438415
open scoped Topology

-- adapted from `scaleConcave` in proofs/mo-446657.lean
private theorem secant_sq {z : ℝ} (hz : Real.cos z ≠ 0) :
    1 / Real.cos z ^ 2 = 1 + Real.tan z ^ 2 := by
  have hinv := congrArg (fun t : ℝ => t⁻¹) (Real.inv_one_add_tan_sq hz)
  simpa only [one_div, inv_inv] using hinv.symm

theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  let u : ℝ → ℝ := fun y => (a + y) / (2 * b)
  change Real.cos (u x) ≠ 0 at hx
  have du (y : ℝ) : HasDerivAt u (1 / (2 * b)) y :=
    ((hasDerivAt_id y).const_add a).div_const (2 * b)
  have dtan (y : ℝ) (hy : Real.cos (u y) ≠ 0) :
      HasDerivAt (fun z => Real.tan (u z))
        ((1 + Real.tan (u y) ^ 2) * (1 / (2 * b))) y := by
    rw [← secant_sq hy]
    exact (Real.hasDerivAt_tan hy).comp y (du y)
  have hpos (y : ℝ) : 0 < 1 + Real.tan (u y) ^ 2 := by positivity
  have dh (y : ℝ) (hy : Real.cos (u y) ≠ 0) :
      HasDerivAt (h a b C) (Real.tan (u y) / b) y := by
    have dlog := (((dtan y hy).pow 2).const_add 1).log (hpos y).ne'
    refine (dlog.sub_const (Real.log (2 * C * b ^ 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [hb, (hpos y).ne']
  have hcont : ContinuousAt (fun y => Real.cos (u y)) x :=
    ((Real.hasDerivAt_cos (u x)).comp x (du x)).continuousAt
  have hnear : deriv (h a b C) =ᶠ[𝓝 x] (fun y => Real.tan (u y) / b) :=
    (hcont.eventually_ne hx).mono fun y hy => (dh y hy).deriv
  have hconst : 0 < 2 * C * b ^ 2 := by positivity
  rw [hnear.deriv_eq, ((dtan x hx).div_const b).deriv]
  change (1 + Real.tan (u x) ^ 2) * (1 / (2 * b)) / b =
    C * Real.exp (Real.log (1 + Real.tan (u x) ^ 2) - Real.log (2 * C * b ^ 2))
  rw [Real.exp_sub, Real.exp_log (hpos x), Real.exp_log hconst]
  field_simp [hb, hC.ne']
