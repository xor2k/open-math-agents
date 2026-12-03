import OMAStatements.S_mo_230847

open OMA.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hmul (u : ℂ) :
      u * starRingEnd ℂ u = (Complex.normSq u : ℂ) := by
    first
    | exact Complex.mul_conj u
    | apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
  have hdet :
      Matrix.det (Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    change z * starRingEnd ℂ z - w * (-(starRingEnd ℂ w)) = _
    simp only [mul_neg, sub_neg_eq_add, hmul, Complex.ofReal_add]
  refine ⟨hdet, ?_⟩
  intro h
  have hpos (u : ℂ) (hu : u ≠ 0) : 0 < Complex.normSq u := by
    apply lt_of_le_of_ne (Complex.normSq_nonneg u)
    intro he
    exact hu (Complex.normSq_eq_zero.mp he.symm)
  have hsum : 0 < Complex.normSq z + Complex.normSq w := by
    rcases h with hz | hw
    · exact add_pos_of_pos_of_nonneg (hpos z hz) (Complex.normSq_nonneg w)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (hpos w hw)
  rw [hdet]
  intro he
  exact (ne_of_gt hsum) (Complex.ofReal_eq_zero.mp he)
