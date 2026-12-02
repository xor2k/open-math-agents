import OMAStatements.S_mo_257399
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have h1 : OMA.S_mo_257399.e (Complex.exp (Real.pi / 4 * Complex.I)) (-Complex.I) = 3 / 8 := by
    unfold OMA.S_mo_257399.e
    have : (-Complex.I) / Complex.exp (Real.pi / 4 * Complex.I)
        = Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      rw [div_eq_iff (Complex.exp_ne_zero _)]
      rw [← Complex.exp_add]
      have : (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I + (Real.pi / 4 * Complex.I))
          = (-(Real.pi / 2) : ℝ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    rw [this, Complex.arg_exp_mul_I]
    have hp := Real.pi_pos
    have : toIocMod Real.two_pi_pos (-Real.pi) (-(3 * Real.pi / 4)) = -(3 * Real.pi / 4) := by
      rw [toIocMod_eq_self]; constructor <;> linarith
    rw [this]
    rw [abs_neg, abs_of_pos (by linarith)]
    field_simp
    ring
  rw [h1] at h
  have := Real.pi_gt_three
  linarith
