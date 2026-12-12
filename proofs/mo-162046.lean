import OMAStatements.S_mo_162046

namespace OMA.S_mo_162046

private lemma power_term {x : ℝ} (hx : 0 < x) :
    ((4 / 3 : ℝ) * x ^ ((4 : ℝ) / 3 - 1)) ^ 2 *
      (4 / 3 * ((4 / 3 - 1) * x ^ ((4 : ℝ) / 3 - 1 - 1))) = 64 / 81 := by
  rw [mul_pow, sq (x ^ ((4 : ℝ) / 3 - 1)), ← Real.rpow_add hx,
      ← mul_assoc (4 / 3 : ℝ) (4 / 3 - 1), mul_mul_mul_comm,
      ← Real.rpow_add hx]
  norm_num

end OMA.S_mo_162046

open OMA.S_mo_162046

theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  simp only [uxx, uxy, uyy, ux, uy, aronsson, deriv_sub_const, deriv_const_sub,
    Real.deriv_rpow_const, deriv_const, deriv_const_mul_field, mul_zero, add_zero]
  have hneg (f : ℝ → ℝ) : deriv (fun s => -f s) y = -deriv f y :=
    deriv.neg (f := f)
  rw [neg_sq, hneg, deriv_const_mul_field, Real.deriv_rpow_const, mul_neg,
    power_term hx, power_term hy, add_neg_cancel]
