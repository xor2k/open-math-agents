import OMAStatements.S_mo_392144

namespace OMA.S_mo_392144_sol

open OMA.S_mo_392144

private lemma cosh_dist_eq_u (z w : UpperHalfPlane) :
    Real.cosh (dist z w) = 1 + 2 * (‖(z : ℂ) - (w : ℂ)‖ ^ 2 / (4 * z.im * w.im)) := by
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq]
  have hz : z.im ≠ 0 := ne_of_gt z.im_pos
  have hw : w.im ≠ 0 := ne_of_gt w.im_pos
  field_simp
  ring

private lemma det_matOfUpper (z : UpperHalfPlane) :
    (matOfUpper z).det = z.im := by
  simp [matOfUpper, Matrix.det_fin_two_of]

private lemma inv_matOfUpper_mul (z w : UpperHalfPlane) :
    (matOfUpper w)⁻¹ * matOfUpper z =
      !![z.im / w.im, (z.re - w.re) / w.im; 0, 1] := by
  have hw : w.im ≠ 0 := ne_of_gt w.im_pos
  rw [Matrix.inv_def, det_matOfUpper]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOfUpper, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  ring

end OMA.S_mo_392144_sol

open OMA.S_mo_392144_sol in
theorem OMA.solution : type_of% @OMA.S_mo_392144.main := by
  intro z w
  refine ⟨cosh_dist_eq_u z w, ?_⟩
  rw [cosh_dist_eq_u, inv_matOfUpper_mul]
  have hz : z.im ≠ 0 := ne_of_gt z.im_pos
  have hw : w.im ≠ 0 := ne_of_gt w.im_pos
  simp only [OMA.S_mo_392144.frobNormSq, Matrix.det_fin_two_of, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, mul_zero, sub_zero]
  apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (div_ne_zero hz hw))).2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp
  ring
