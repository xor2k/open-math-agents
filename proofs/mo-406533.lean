import OMAStatements.S_mo_406533

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ _ a s z L P D
  have hrow : P - D = P.updateRow a (P a + (-s) • Pi.single a (1 : ℝ)) := by
    ext i j
    by_cases hi : i = a
    · subst i
      by_cases hj : a = j
      · subst j
        simp [D, sub_eq_add_neg]
      · simp [D, hj, Ne.symm hj]
    · simp [D, hi, Ne.symm hi]
  have hdet : (P - D).det = P.det - s * P.adjugate a a := by
    rw [hrow, det_updateRow_add, det_updateRow_smul, updateRow_eq_self,
      ← adjugate_apply, neg_mul, ← sub_eq_add_neg]
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    Algebra.algebraMap_eq_smul_one, sub_add_eq_sub_sub]
  change (P - D).det = 0 ↔ _
  rw [hdet]
