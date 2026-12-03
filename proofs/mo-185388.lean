import OMAStatements.S_mo_185388
import Mathlib

namespace H185388
open OMA.S_mo_185388
lemma hs (t : ℝ) : x1 t ^ 2 + y1 t ^ 2 = 5 + 4 * Real.cos t := by
  simp only [x1, y1, Real.sin_two_mul, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]
lemma hc (t : ℝ) : x1 t * y2 t - x2 t * y1 t = 9 + 6 * Real.cos t := by
  simp only [x1, y1, x2, y2, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (1 + 4 * Real.cos t) * (1 + 8 * Real.cos t) * Real.sin_sq_add_cos_sq t
end H185388
open OMA.S_mo_185388 in
theorem OMA.solution : type_of% @OMA.S_mo_185388.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, fun t => ?_⟩
  · have := (((Real.hasDerivAt_cos t).add ((hasDerivAt_id t).const_mul 2).cos).add_const 1)
    exact this.congr_deriv (by simp [x1]; ring)
  · have := ((Real.hasDerivAt_sin t).add ((hasDerivAt_id t).const_mul 2).sin)
    exact this.congr_deriv (by simp [y1]; ring)
  · have := ((Real.hasDerivAt_sin t).neg.sub (((hasDerivAt_id t).const_mul 2).sin.const_mul 2))
    exact this.congr_deriv (by simp [x2]; ring)
  · have := ((Real.hasDerivAt_cos t).add (((hasDerivAt_id t).const_mul 2).cos.const_mul 2))
    exact this.congr_deriv (by simp [y2]; ring)
  · rw [H185388.hs, H185388.hc]
    have c1 := Real.neg_one_le_cos t
    have hp : (0:ℝ) < 5 + 4 * Real.cos t := by linarith
    have hq : (0:ℝ) < 9 + 6 * Real.cos t := by linarith
    have hsq := Real.sqrt_pos.mpr hp
    rw [abs_of_pos hq, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp, Real.rpow_one,
      ← Real.sqrt_eq_rpow, div_eq_iff hq.ne']
    constructor
    · intro h
      have : 2 * (5 + 4 * Real.cos t) = 9 + 6 * Real.cos t := by
        have := mul_right_cancel₀ hsq.ne' (show 2 * (5 + 4 * Real.cos t) * √(5 + 4 * Real.cos t) = (9 + 6 * Real.cos t) * √(5 + 4 * Real.cos t) by linarith)
        exact this
      linarith
    · intro h; rw [h]; ring
