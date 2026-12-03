import OMAStatements.S_mo_288295

open OMA.S_mo_288295

theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hx
  have hdet : (fun l : ℝ => (gaussKernel x l).det) =
      fun l : ℝ => 1 - Real.exp (-(2 * ‖x 0 - x 1‖ ^ 2) * l) := by
    ext l
    rw [Matrix.det_fin_two]
    simp only [gaussKernel, Matrix.of_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [norm_sub_rev (x 1) (x 0), ← Real.exp_add]
    congr 2
    ring
  rw [hdet]
  refine ⟨?_, fun k hk => ?_⟩
  · show iteratedDeriv 1 (fun l : ℝ => 1 - Real.exp (-(2 * ‖x 0 - x 1‖ ^ 2) * l)) 0 ≠ 0
    rw [iteratedDeriv_one]
    have hderiv : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(2 * ‖x 0 - x 1‖ ^ 2) * l))
        (2 * ‖x 0 - x 1‖ ^ 2) 0 := by
      have h1 : HasDerivAt (fun l : ℝ => -(2 * ‖x 0 - x 1‖ ^ 2) * l) (-(2 * ‖x 0 - x 1‖ ^ 2)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-(2 * ‖x 0 - x 1‖ ^ 2))
      have h2 := h1.exp
      have h3 : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(2 * ‖x 0 - x 1‖ ^ 2) * l))
          (0 - Real.exp (-(2 * ‖x 0 - x 1‖ ^ 2) * 0) * -(2 * ‖x 0 - x 1‖ ^ 2)) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
      simpa using h3
    rw [hderiv.deriv]
    have hnorm : ‖x 0 - x 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
    positivity
  · by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos (by omega)
    subst hk_eq
    simp [iteratedDeriv_zero] at hk
