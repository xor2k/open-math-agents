import OMAStatements.S_mo_181824

open OMA.S_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hcomp (x : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a - b) x := by
    rw [inner_sub_left]
    exact sub_pos.symm
  let d := a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let x := ‖d‖⁻¹ • d
  have hxnorm : ‖x‖ = 1 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
    exact inv_mul_cancel₀ hnorm.ne'
  have hxpos : 0 < inner ℝ d x := by
    dsimp [x]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  refine ⟨hcomp, ⟨x, hxnorm, (hcomp x).2 hxpos⟩, -x, ?_, ?_⟩
  · simpa only [norm_neg] using hxnorm
  · have hneg : inner ℝ (a - b) (-x) < 0 := by
      change inner ℝ d (-x) < 0
      rw [inner_neg_right]
      exact neg_neg_of_pos hxpos
    rw [inner_sub_left] at hneg
    exact sub_neg.mp hneg
