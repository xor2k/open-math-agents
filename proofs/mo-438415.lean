import OMAStatements.S_mo_438415
import Mathlib

open OMA.S_mo_438415 in
theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  have hu : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (a + y) / (2 * b)) (1 / (2 * b)) y := by
    intro y
    simpa using ((hasDerivAt_id y).const_add a).div_const (2 * b)
  have h1 : ∀ y : ℝ, Real.cos ((a + y) / (2 * b)) ≠ 0 →
      HasDerivAt (h a b C) (Real.tan ((a + y) / (2 * b)) / b) y := by
    intro y hy
    have ht := (Real.hasDerivAt_tan hy).comp y (hu y)
    have hp := ht.pow 2
    have hf := (hp.const_add 1)
    have hpos : (1 + Real.tan ((a + y) / (2 * b)) ^ 2) ≠ 0 := by positivity
    have hl := (hf.log hpos).sub_const (Real.log (2 * C * b ^ 2))
    refine hl.congr_deriv ?_
    simp only [Function.comp, Pi.pow_apply]
    have hc2 : Real.cos ((a + y) / (2 * b)) ^ 2 ≠ 0 := pow_ne_zero 2 hy
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_sq_add_cos_sq ((a + y) / (2 * b))
    norm_num
    field_simp
    linear_combination (-Real.sin ((a + y) / (2 * b))) * hs
  have hev : deriv (h a b C) =ᶠ[nhds x] fun y => Real.tan ((a + y) / (2 * b)) / b := by
    have hc : ContinuousAt (fun y : ℝ => Real.cos ((a + y) / (2 * b))) x := by fun_prop
    filter_upwards [hc.eventually_ne hx] with y hy
    exact (h1 y hy).deriv
  have h2 : HasDerivAt (fun y => Real.tan ((a + y) / (2 * b)) / b) (1 / Real.cos ((a + x) / (2 * b)) ^ 2 * (1 / (2 * b)) / b) x :=
    by
    have ht := (Real.hasDerivAt_tan hx).comp x (hu x)
    exact ht.div_const b
  rw [hev.deriv_eq, h2.deriv]
  have hc2 : Real.cos ((a + x) / (2 * b)) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hs := Real.sin_sq_add_cos_sq ((a + x) / (2 * b))
  have he : Real.exp (h a b C x) = (1 + Real.tan ((a + x) / (2 * b)) ^ 2) / (2 * C * b ^ 2) := by
    unfold h
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [he, Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [hs]
