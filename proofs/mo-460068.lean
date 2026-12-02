import OMAStatements.S_mo_460068

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K hardy ψ φ hψ hsψ hφ hsφ
  have translated (y : EuclideanSpace ℝ (Fin 3)) :
      (∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    -- The translated test function is adapted from `translateTestFunction` in erdos-1040.lean.
    have h := hardy (fun x => ψ (x + y))
      (hψ.comp (contDiff_id.add contDiff_const)) (hsψ.comp_homeomorph (Homeomorph.addRight y))
    simp_rw [fderiv_comp_add_right] at h
    rw [integral_add_right_eq_self (fun x => ‖fderiv ℝ ψ x‖ ^ 2) y] at h
    convert h using 1
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun x => ψ x ^ 2 / ‖x - y‖ ^ 2) y).symm
  have weighted (y : EuclideanSpace ℝ (Fin 3)) :
      (∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2) ≤
        K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by
    simp only [mul_div_right_comm, integral_mul_const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (translated y) (sq_nonneg _)
  have hsφsq : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) :=
    hsφ.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hφsq : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) :=
    (hφ.continuous.pow 2).integrable_of_hasCompactSupport hsφsq
  have hmajor : Integrable (fun y => K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) := by
    simpa only [integral_mul_const, ← mul_assoc] using
      hφsq.const_mul (K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (ae_of_all _ fun y => integral_nonneg fun x => by positivity)
    hmajor (ae_of_all _ weighted)
