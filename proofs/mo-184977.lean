import OMAStatements.S_mo_184977

open OMA.S_mo_184977

open Matrix
theorem OMA.solution : type_of% @OMA.S_mo_184977.main := by
  intro V _ _ G _ w hG
  obtain ⟨col⟩ := hG.IsAcyclic.colorable_two
  let c : V → Bool := fun v => decide (col v = 0)
  have hsq : signs c * signs c = 1 := by
    unfold signs
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext v
    split <;> norm_num
  have hadj : ∀ u v, G.Adj u v → c u = !c v := by
    intro u v h
    have hne := col.valid h
    simp only [c]
    revert hne
    generalize col u = a
    generalize col v = b
    revert a b
    decide
  have hconj : signs c * (-(plumb G w)) * signs c = plumb G (-w) := by
    ext u v
    unfold signs
    rw [mul_diagonal, diagonal_mul]
    simp only [plumb, Matrix.neg_apply, Matrix.add_apply, Pi.neg_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases huv : u = v
    · subst huv
      simp only [diagonal_apply_eq, G.irrefl, if_false, add_zero]
      split <;> simp
    · simp only [diagonal_apply_ne _ huv, zero_add]
      by_cases h : G.Adj u v
      · rw [if_pos h, hadj u v h]
        cases c v <;> norm_num
      · simp [h]
  have hU : IsUnit (signs c) := isUnit_iff_exists.mpr ⟨signs c, hsq, hsq⟩
  have hstar : star (signs c) = signs c := by
    rw [star_eq_conjTranspose]
    unfold signs
    rw [diagonal_conjTranspose, star_trivial]
  refine ⟨c, hsq, hconj, ?_, ?_, ?_⟩
  · rw [← hconj]
    have := Matrix.IsUnit.posDef_star_right_conjugate_iff (x := -(plumb G w)) hU
    rw [hstar] at this
    exact this.symm
  · rw [← hconj]
    have := Matrix.IsUnit.posSemidef_star_right_conjugate_iff (x := -(plumb G w)) hU
    rw [hstar] at this
    exact this.symm
  · have hd : (signs c).det * (signs c).det = 1 := by
      rw [← det_mul, hsq, det_one]
    rw [← hconj, det_mul, det_mul, mul_right_comm, hd, one_mul, det_neg, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul]
