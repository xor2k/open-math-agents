import OMAStatements.S_mo_41739

open OMA.S_mo_41739
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_41739.main := by
  intro v w hv hw
  have hdet :
      Complex.normSq (inner2 v w) +
        Complex.normSq (v 0 * w 1 - v 1 * w 0) =
      (Complex.normSq (v 0) + Complex.normSq (v 1)) *
        (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
    simp only [inner2, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hv, hw, one_mul] at hdet
  have hsq : ‖inner2 v w‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm]
    linarith only [hdet, Complex.normSq_nonneg (v 0 * w 1 - v 1 * w 0)]
  have hn : 0 ≤ ‖inner2 v w‖ := norm_nonneg _
  have hn₁ : ‖inner2 v w‖ ≤ 1 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < ‖inner2 v w‖ + 1 by linarith only [hn])
    nlinarith only [hp, hsq]
  have hdot :
      (∑ i : Fin 3, toSphere v i * toSphere w i) =
      2 * Complex.normSq (inner2 v w) - 1 := by
    calc
      (∑ i : Fin 3, toSphere v i * toSphere w i) =
          2 * Complex.normSq (inner2 v w) -
            (Complex.normSq (v 0) + Complex.normSq (v 1)) *
              (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
        rw [Fin.sum_univ_three]
        change
          (2 * (star (v 0) * v 1).re) * (2 * (star (w 0) * w 1).re) +
            (2 * (star (v 0) * v 1).im) * (2 * (star (w 0) * w 1).im) +
            (Complex.normSq (v 1) - Complex.normSq (v 0)) *
              (Complex.normSq (w 1) - Complex.normSq (w 0)) = _
        simp only [inner2, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      _ = 2 * Complex.normSq (inner2 v w) - 1 := by rw [hv, hw, one_mul]
  have hcos :
      Real.cos (2 * Real.arccos ‖inner2 v w‖) =
        2 * Complex.normSq (inner2 v w) - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith only [hn]) hn₁, Complex.sq_norm]
  have hangle₀ : 0 ≤ 2 * Real.arccos ‖inner2 v w‖ :=
    mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have hangleπ : 2 * Real.arccos ‖inner2 v w‖ ≤ Real.pi := by
    linarith only [Real.arccos_le_pi_div_two.mpr hn]
  rw [roundDist, dFS, hdot, ← hcos, Real.arccos_cos hangle₀ hangleπ]
